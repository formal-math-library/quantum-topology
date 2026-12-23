import Canon.CobordismLow.Structured.Proofs.Local.Box
import Canon.CobordismLow.Structured.Proofs.Local.Faces
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.CobordismProgram.Chains.Proofs.Basic

/-!
# Cells of chains

A chain over a multi-index gives a map out of the index with one label, sending a map to the
image of the chain.  Attaching such cells is local when their old parts are.

## Main definitions

* `CobordismProgram.Chains.cellHom c`: the map of a chain.

## Main results

* `CobordismProgram.Chains.isLocal_homOfLE_of_cells`: attaching cells with local old parts.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow
open CobordismLow.DimensionOne.Lists

namespace CobordismProgram.Chains

variable {q : Fin 2 → SimplexCategory} {d : Local.Index 2}

/-- The element given by a map out of the index of a chain. -/
def imageElement (c : Chain (op q)) (u : Local.Index.mk 1 q ⟶ d) : Element d :=
  Element.pull u (some ((⟨0, Nat.one_pos⟩ : Fin (Local.Index.mk 1 q).1), c))

/-- The map out of its index given by a chain. -/
def cellHom (c : Chain (op q)) : Local.corep (Local.Index.mk 1 q) ⟶ chainsDiagram :=
  Functor.whiskerRight (show coyoneda.obj (op (Local.Index.mk 1 q)) ⟶ chainElements from
    { app := fun _ ↦ ↾imageElement c
      naturality := fun d d' a ↦ ConcreteCategory.hom_ext _ _ fun u ↦ by
        change imageElement c (u ≫ a) = Element.pull a (imageElement c u)
        exact ConcreteCategory.congr_hom (chainElements.map_comp u a)
          (show chainElements.obj (Local.Index.mk 1 q) from
            some ((⟨0, Nat.one_pos⟩ : Fin (Local.Index.mk 1 q).1), c)) }) discrete

/-- The label of a map is kept exactly when it is in its face. -/
theorem mem_labels_iff (u : Local.Index.mk 1 q ⟶ d) :
    (0 : Fin 1) ∈ Local.labels u ↔ labelMap u.1 (0 : Fin 1) ≠ none := by
  refine Local.mem_labels.trans (not_congr ⟨fun h ↦ ?_, fun h ↦ (finSuccEquiv d.1).injective ?_⟩)
  · exact (congrArg (finSuccEquiv d.1) h).trans finSuccEquiv_zero
  · exact Eq.trans h finSuccEquiv_zero.symm

/-- The image of a map lies in a class when it loses the label or the pieces of its segment
do. -/
theorem hasMem_imageElement_iff (V : AtomClass) (c : Chain (op q))
    (u : Local.Index.mk 1 q ⟶ d) :
    V.HasMem (imageElement c u) ↔
      ((0 : Fin 1) ∈ Local.labels u → V.Mem (atoms (c.pull u.2))) := by
  rw [mem_labels_iff, Option.ne_none_iff_exists']
  constructor
  · rintro h ⟨β, hβ⟩
    refine h (β, c.pull u.2) ?_
    change (labelMap u.1 (0 : Fin 1)).map _ = _
    rw [hβ]
    rfl
  · intro h y hy
    obtain ⟨β, hβ, rfl⟩ := Option.map_eq_some_iff.1 (show (labelMap u.1 (0 : Fin 1)).map
      (·, c.pull u.2) = some y from hy)
    exact h ⟨β, hβ⟩

/-- An element with a chain is an image when its chain is. -/
theorem exists_imageElement_eq {c : Chain (op q)} {x : Fin d.1 × Chain d.2}
    (g : op q ⟶ d.2) (h : c.pull g = x.2) :
    ∃ u : Local.Index.mk 1 q ⟶ d, imageElement c u = some x := by
  refine ⟨(SegalGamma.ofFun fun _ ↦ (finSuccEquiv d.1).symm (some x.1), g), ?_⟩
  change (labelMap (SegalGamma.ofFun fun _ ↦ (finSuccEquiv d.1).symm (some x.1)) (0 : Fin 1)).map
    (·, c.pull g) = some x
  rw [show labelMap (SegalGamma.ofFun fun _ ↦ (finSuccEquiv d.1).symm (some x.1)) (0 : Fin 1) =
    some x.1 from (finSuccEquiv d.1).apply_symm_apply _, h]
  rfl

/-- Maps out of an index with one label which keep it are determined by the label and the map of
multi-indices. -/
theorem hom_ext_of_some {u v : Local.Index.mk 1 q ⟶ d} {β : Fin d.1}
    (hu : labelMap u.1 (0 : Fin 1) = some β) (hv : labelMap v.1 (0 : Fin 1) = some β)
    (h : u.2 = v.2) : u = v := by
  refine Prod.ext (SegalGamma.hom_ext fun j ↦ ?_) h
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ (j : Fin (1 + 1))
  · exact u.1.hom.map_point.trans v.1.hom.map_point.symm
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (finSuccEquiv _).injective (hu.trans hv.symm)

/-- **Attaching cells.**  If the larger class is covered by the smaller one and the images of
chains, injectively outside the smaller one, and the old parts of the chains are local, then the
smaller class is local in the larger one. -/
theorem isLocal_homOfLE_of_cells {ι : Type} (k : ι → Fin 2 → SimplexCategory)
    (c : ∀ i, Chain (op (k i))) {V W : AtomClass} (hVW : V ≤ W)
    (hmem : ∀ i, W.Mem (atoms (c i)))
    (hcover : ∀ {d : Local.Index 2} (x : Fin d.1 × Chain d.2), W.Mem (atoms x.2) →
      ¬ V.Mem (atoms x.2) → ∃ i g, (c i).pull g = x.2)
    (hinj : ∀ {q : (Fin 2 → SimplexCategory)ᵒᵖ} (i j : ι) (g : op (k i) ⟶ q) (g' : op (k j) ⟶ q),
      ¬ V.Mem (atoms ((c i).pull g)) → (c i).pull g = (c j).pull g' →
        ∃ h : i = j, g = eqToHom (congrArg (fun t ↦ op (k t)) h) ≫ g')
    (hold : ∀ i, Local.IsLocal (Local.Sub.preimage (cellHom (c i)) V.sub).ι) :
    Local.IsLocal (Local.Sub.homOfLE (AtomClass.sub_mono hVW)) := by
  let φ : Local.sigmaDiagram (fun i ↦ Local.corep (Local.Index.mk 1 (k i))) ⟶ chainsDiagram :=
    Local.sigmaDesc fun i ↦ cellHom (c i)
  refine Local.Sub.isLocal_of_attach φ (AtomClass.sub_mono hVW) (fun {d _} y ↦ ?_)
    (fun {d _} z hz ↦ ?_) (fun {d _} y y' hy _ e ↦ ?_) ?_
  · obtain ⟨i, u⟩ := y
    change W.HasMem (imageElement (c i) u)
    exact AtomClass.HasMem.pull (z := some ((⟨0, Nat.one_pos⟩ : Fin (Local.Index.mk 1 (k i)).1),
      c i)) (fun x hx ↦ Option.some.inj hx ▸ hmem i) u
  · by_cases hV : V.HasMem (d := d) z
    · exact Or.inl hV
    · refine Or.inr ?_
      simp only [AtomClass.HasMem, not_forall] at hV
      obtain ⟨x, rfl, hx⟩ := hV
      obtain ⟨i, g, hg⟩ := hcover x (hz x rfl) hx
      obtain ⟨u, hu⟩ := exists_imageElement_eq (d := d) g hg
      exact ⟨⟨i, u⟩, hu⟩
  · obtain ⟨i, u⟩ := y
    obtain ⟨j, v⟩ := y'
    change ¬ V.HasMem (imageElement (c i) u) at hy
    change imageElement (c i) u = imageElement (c j) v at e
    obtain ⟨h0, hV⟩ := Classical.not_imp.1 ((hasMem_imageElement_iff V (c i) u).not.1 hy)
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 ((mem_labels_iff u).1 h0)
    obtain ⟨γ, hγ, hpair⟩ := Option.map_eq_some_iff.1 (show (labelMap v.1 (0 : Fin 1)).map
      (·, (c j).pull v.2) = some (β, (c i).pull u.2) from e.symm.trans (by
        change (labelMap u.1 (0 : Fin 1)).map _ = _
        rw [hβ]
        rfl))
    obtain ⟨rfl, hc⟩ := Prod.mk.inj hpair
    obtain ⟨rfl, hg⟩ := hinj i j u.2 v.2 hV hc.symm
    exact congrArg (Sigma.mk i) (hom_ext_of_some hβ hγ (by simpa using hg))
  · let S := Local.Sub.preimage φ V.sub
    let e : Local.sigmaDiagram (fun i ↦ (Local.Sub.preimage (cellHom (c i)) V.sub).toDiagram) ⟶
        S.toDiagram := Local.sigmaDesc fun i ↦ Local.Sub.lift
      ((Local.Sub.preimage (cellHom (c i)) V.sub).ι ≫
        Local.sigmaι (X := fun i ↦ Local.corep (Local.Index.mk 1 (k i))) i) S fun z ↦ z.2
    have : IsIso e := Local.isIso_of_bijective e fun d l ↦
      ⟨fun ⟨i, z, hz⟩ ⟨j, w, hw⟩ he ↦ by
        obtain ⟨rfl, hwz⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val he)
        obtain rfl := eq_of_heq hwz
        rfl,
      fun ⟨⟨i, z⟩, hz⟩ ↦ ⟨⟨i, z, hz⟩, rfl⟩⟩
    have h1 : Local.IsLocal (Local.sigmaMap fun i ↦
        (Local.Sub.preimage (cellHom (c i)) V.sub).ι) := Local.isLocal_sigmaMap _ hold
    have h2 : Local.IsLocal (e ≫ S.ι) := h1
    exact (Local.isLocal_of_isIso e).of_comp_left h2

end CobordismProgram.Chains
