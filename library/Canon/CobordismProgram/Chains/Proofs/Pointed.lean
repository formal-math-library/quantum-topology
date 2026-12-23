import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable
import Canon.CobordismProgram.Chains.Proofs.Base

/-!
# The left adjoint among chains

A chain with one slot and one component gives its images, one for each map which keeps the label,
and besides them the element without a chain.  Its index is local in these, since forgetting the
label is.  So maps out of the chains of the straight walk downwards are values at its index.

## Main definitions

* `CobordismProgram.Chains.noneSub`: the elements without a chain.
* `CobordismProgram.Chains.fallChain`, `toFallClass`: the walk downwards over one level, and the
  map of its index onto its images.

## Main results

* `CobordismProgram.Chains.isLocal_lift_cellHom`: an index is local in the images of its chain.
* `CobordismProgram.Chains.isLocal_toFallClass`: the left adjoint is free.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow
open CobordismLow.DimensionOne.Lists

noncomputable section

namespace CobordismProgram.Chains

/-- The elements without a chain. -/
def noneSub : Local.Sub chainsDiagram :=
  Local.Sub.ofMem (fun {d _} z ↦ (z : Element d) = none) (fun _ _ h ↦ h) fun a _ z h ↦ by
    change Element.pull a (z : Element _) = none
    rw [h]
    rfl

/-- The elements without a chain are in every class. -/
theorem noneSub_le (V : AtomClass) : noneSub ≤ V.sub :=
  fun _ _ _ hz _ hx ↦ (Option.some_ne_none _ (hx.symm.trans hz)).elim

/-- The index without labels and levels has one map out. -/
theorem noLabel_hom_ext {d : Local.Index 2}
    (u v : Local.Index.mk 0 (fun _ : Fin 2 ↦ ⦋0⦌) ⟶ d) : u = v := by
  refine Prod.ext (SegalGamma.hom_ext fun j ↦ ?_) (Quiver.Hom.unop_inj (funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
      Subsingleton.elim (α := Fin 1) _ _))))
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact u.1.hom.map_point.trans v.1.hom.map_point.symm

/-- Nothing is local in the elements without a chain. -/
theorem isLocal_bot_noneSub :
    Local.IsLocal (Local.Sub.homOfLE
      (fun _ _ _ h ↦ h.elim : Local.Sub.empty chainsDiagram ≤ noneSub)) := by
  let k₀ : Fin 2 → SimplexCategory := fun _ ↦ ⦋0⦌
  let φ : Local.corep (Local.Index.mk 0 k₀) ⟶ chainsDiagram :=
    { app := fun d ↦
        { app := fun _ ↦ ↾fun _ ↦ (none : Element d)
          naturality := fun _ _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }
  let e := Local.Sub.lift φ noneSub fun _ ↦ rfl
  have : IsIso e := Local.Sub.isIso_lift _ _ _
    (fun {d _} u v _ ↦ noLabel_hom_ext (d := d) u v) fun {d _} z hz ↦
      ⟨(SegalGamma.ofFun fun i ↦ i.elim0,
        Quiver.Hom.op fun i ↦ SimplexCategory.const _ _ 0), hz.symm⟩
  let e₀ : (Local.Sub.empty (Local.corep (Local.Index.mk 0 k₀))).toDiagram ⟶
      (Local.Sub.empty chainsDiagram).toDiagram :=
    Local.Sub.lift ((Local.Sub.empty _).ι ≫ φ) _ fun z ↦ z.2.elim
  have : IsIso e₀ := Local.Sub.isIso_of_isEmpty e₀ (fun _ _ ↦ ⟨fun z ↦ z.2⟩)
    fun _ _ ↦ ⟨fun z ↦ z.2⟩
  exact (Local.isLocal_of_isIso e₀).of_comp_left
    (show Local.IsLocal ((Local.Sub.empty (Local.corep (Local.Index.mk 0 k₀))).ι ≫ e) from
      (Local.isLocal_empty_corep k₀).comp (Local.isLocal_of_isIso e))

variable {q : Fin 2 → SimplexCategory} (c : Chain (op q))

/-- The maps losing the chain are those losing the label. -/
theorem preimage_noneSub :
    Local.Sub.preimage (cellHom c) noneSub = Local.part (Local.noLabels 1 q) :=
  Local.Sub.ext fun {d _} (u : Local.Index.mk 1 q ⟶ d) ↦ by
    change (labelMap u.1 (0 : Fin 1)).map _ = none ↔ Local.labels (d := d) u = ∅
    rw [Option.map_eq_none_iff]
    refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.2 fun i hi ↦ ?_, fun h ↦ ?_⟩
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      exact (mem_labels_iff u).1 hi h
    · exact not_not.1 fun h' ↦ Finset.notMem_empty _ (h ▸ (mem_labels_iff u).2 h')

/-- The maps losing the label are local in the elements without a chain. -/
theorem isLocal_preimage_noneSub :
    Local.IsLocal (Local.Sub.lift ((Local.Sub.preimage (cellHom c) noneSub).ι ≫ cellHom c)
      noneSub fun z ↦ z.2) := by
  let j : (Local.part (⊥ : LowerSet (Local.Face 1 q))).toDiagram ⟶
      (Local.Sub.empty chainsDiagram).toDiagram :=
    Local.Sub.lift ((Local.part _).ι ≫ cellHom c) _ fun z ↦ z.2.elim
  have : IsIso j := Local.Sub.isIso_of_isEmpty j (fun _ _ ↦ ⟨fun z ↦ z.2⟩)
    fun _ _ ↦ ⟨fun z ↦ z.2⟩
  have hS₀ : ∀ (X : Local.Sub (Local.corep (Local.Index.mk 1 q)))
      (hX : Local.part (⊥ : LowerSet (Local.Face 1 q)) ≤ X),
      Local.part (Local.noLabels 1 q) = X → Local.IsLocal (Local.Sub.homOfLE hX) := by
    rintro X hX rfl
    exact Local.isLocal_bot_noLabels 1 q
  have hle : Local.part (⊥ : LowerSet (Local.Face 1 q)) ≤ Local.Sub.preimage (cellHom c) noneSub :=
    fun _ _ _ h ↦ h.elim
  have e : Local.Sub.homOfLE hle ≫
      Local.Sub.lift ((Local.Sub.preimage (cellHom c) noneSub).ι ≫ cellHom c) noneSub
        (fun z ↦ z.2) =
      j ≫ Local.Sub.homOfLE
        (fun _ _ _ h ↦ h.elim : Local.Sub.empty chainsDiagram ≤ noneSub) := by
    ext d l z
    exact z.2.elim
  refine (hS₀ _ hle (preimage_noneSub c).symm).of_comp_left ?_
  rw [e]
  exact (Local.isLocal_of_isIso j).comp isLocal_bot_noneSub

/-- Maps with the same image keeping the label are equal. -/
theorem eq_of_imageElement_eq
    (hinj : ∀ {q' : (Fin 2 → SimplexCategory)ᵒᵖ} (g g' : op q ⟶ q'),
      c.pull g = c.pull g' → g = g')
    {d : Local.Index 2} {u v : Local.Index.mk 1 q ⟶ d} (hu : imageElement c u ≠ none)
    (e : imageElement c u = imageElement c v) : u = v := by
  obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 fun h : labelMap u.1 (0 : Fin 1) = none ↦
    hu (show (labelMap u.1 (0 : Fin 1)).map _ = none by rw [h]; rfl)
  obtain ⟨γ, hγ, hpair⟩ := Option.map_eq_some_iff.1 (show (labelMap v.1 (0 : Fin 1)).map
    (·, c.pull v.2) = some (β, c.pull u.2) from e.symm.trans (by
      change (labelMap u.1 (0 : Fin 1)).map _ = _
      rw [hβ]
      rfl))
  obtain ⟨rfl, hc⟩ := Prod.mk.inj hpair
  exact hom_ext_of_some hβ hγ (hinj _ _ hc.symm)

/-- **An index is local in the images of its chain**, when maps keeping the label give different
images. -/
theorem isLocal_lift_cellHom {W : AtomClass}
    (hmem : ∀ {d : Local.Index 2} (u : Local.Index.mk 1 q ⟶ d), W.HasMem (imageElement c u))
    (hcover : ∀ {d : Local.Index 2} (x : Fin d.1 × Chain d.2),
      W.Mem (atoms x.2) → ∃ g, c.pull g = x.2)
    (hinj : ∀ {q' : (Fin 2 → SimplexCategory)ᵒᵖ} (g g' : op q ⟶ q'),
      c.pull g = c.pull g' → g = g') :
    Local.IsLocal (Local.Sub.lift (cellHom c) W.sub fun {d _} u ↦ hmem (d := d) u) := by
  have sq := Local.Sub.isPushout_attach (cellHom c) (noneSub_le W)
    (fun {d _} u ↦ hmem (d := d) u) (fun {d _} z hz ↦ ?_)
    fun {d _} u v hu _ e ↦ eq_of_imageElement_eq c hinj (d := d) hu e
  · exact Local.IsLocal.pushout_map (IsPushout.of_horiz_isIso ⟨by
        rw [Category.id_comp, Category.comp_id]⟩ :
        IsPushout (𝟙 _) (Local.Sub.preimage (cellHom c) noneSub).ι
          (Local.Sub.preimage (cellHom c) noneSub).ι (𝟙 _)) sq
      (p := 𝟙 _) (q := Local.Sub.lift ((Local.Sub.preimage (cellHom c) noneSub).ι ≫ cellHom c)
        noneSub fun z ↦ z.2) (r := 𝟙 _) rfl
      rfl sq.w.symm
      rfl (Local.isLocal_of_isIso _)
      (isLocal_preimage_noneSub c) (Local.isLocal_of_isIso _)
  · rcases (show Element d from z).eq_none_or_eq_some with h | ⟨x, h⟩
    · exact Or.inl h
    · obtain ⟨g, hg⟩ := hcover x (hz x h)
      obtain ⟨u, hu⟩ := exists_imageElement_eq (d := d) g hg
      exact Or.inr ⟨u, hu.trans h.symm⟩

/-! ### The left adjoint -/

/-- The walk downwards across one level: from the minus side to the plus side. -/
def fallChain : Chain (op (multiIndex 1 0)) :=
  ComposableArrows.mk₁ (show (⟨false⟩ : Walks 0) ⟶ ⟨true⟩ from
    ⟨[((0, false), ())], by simp [Walks.slab, Mark.inn, Mark.out]⟩)

/-- Its one component. -/
theorem atoms_fallChain : atoms fallChain = [word 0 false []] :=
  rfl

/-- It has one component in its slot. -/
theorem isSlotwise_fallChain : IsSlotwise fallChain := fun i ↦ by
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- Its images have no component or one straight walk downwards. -/
theorem hasMem_imageElement_fallChain {d : Local.Index 2}
    (u : Local.Index.mk 1 (multiIndex 1 0) ⟶ d) :
    fallClass.HasMem (imageElement fallChain u) :=
  AtomClass.HasMem.pull (fun _ hx ↦ Option.some.inj hx ▸ mem_fallClass.2 (Or.inr atoms_fallChain)) u

/-- Chains with no component or one straight walk downwards are its images. -/
theorem exists_pull_fallChain {q : (Fin 2 → SimplexCategory)ᵒᵖ} {z : Chain q}
    (hz : fallClass.Mem (atoms z)) : ∃ g, fallChain.pull g = z := by
  let θ : Fin ((q.unop 1).len + 1) →o Fin (0 + 1) := ⟨fun _ ↦ 0, monotone_const⟩
  rcases mem_fallClass.1 hz with h | h
  · let t : Fin 2 := if (z.obj 0).top then 1 else 0
    let g : op (multiIndex 1 0) ⟶ q := Quiver.Hom.op fun i ↦
      match i with
      | 0 => SimplexCategory.Hom.mk ⟨fun _ ↦ t, monotone_const⟩
      | 1 => SimplexCategory.rev.map (SimplexCategory.Hom.mk θ)
    have hid : ∀ {a b : Fin ((multiIndex 1 0 0).len + 1)} (f : a ⟶ b), a = b →
        split (fallChain.map f).1 = [] := by
      rintro a _ f rfl
      rw [Subsingleton.elim f (𝟙 a), fallChain.map_id]
      rfl
    have hg : ∀ i, split ((fallChain.pull g).map (homOfLE (Fin.zero_le i))).1 = [] := fun i ↦ by
      refine (split_pullWalks (levels (g.unop 1)) _).trans ?_
      exact (congrArg (List.flatMap _) (hid _ rfl)).trans rfl
    refine ⟨g, Chain.ext_of_atoms ?_ ((hg (Fin.last _)).trans h.symm) fun i ↦ ?_⟩
    · change (fallChain.obj t).top = (z.obj 0).top
      cases hb : (z.obj 0).top <;> simp [t, hb] <;> rfl
    · rw [hg i]
      have := (split_infix z (Fin.zero_le i) le_rfl (Fin.le_last i)).length_le
      change _ ≤ (atoms z).length at this
      rw [h] at this
      exact (Nat.le_zero.1 this).symm
  · have hflat : (atoms fallChain).flatMap (pieces θ) = atoms z := by
      rw [atoms_fallChain, List.flatMap_singleton, pieces_word_nil, h]
    obtain ⟨g, -, hg⟩ := exists_pull_eq isSlotwise_fallChain θ
      (top_eq_of_atoms θ (by simp [h]) hflat)
      (fun l hl ↦ ⟨word _ false [], by
        obtain rfl := List.mem_singleton.1 (atoms_fallChain ▸ hl)
        exact pieces_word_nil θ false⟩) hflat
    exact ⟨g, hg⟩

/-- Maps with equal images of the walk downwards are equal. -/
theorem eq_of_pull_fallChain {q : (Fin 2 → SimplexCategory)ᵒᵖ} (g g' : op (multiIndex 1 0) ⟶ q)
    (e : fallChain.pull g = fallChain.pull g') : g = g' := by
  have hinj : ∀ x y : Fin 2, (fallChain.obj x).top = (fallChain.obj y).top → x = y := by decide
  refine hom_ext_levels (OrderHom.ext _ _ (funext fun i ↦ hinj _ _ ?_))
    (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
  exact congrArg (fun z : Chain q ↦ (z.obj i).top) e

/-- The index of the left adjoint, onto its images. -/
def toFallClass : Local.corep (Local.Index.mk 1 (multiIndex 1 0)) ⟶ fallClass.sub.toDiagram :=
  Local.Sub.lift (cellHom fallChain) fallClass.sub fun {d _} u ↦
    hasMem_imageElement_fallChain (d := d) u

/-- **The left adjoint is free**: maps out of its images are values at its index. -/
theorem isLocal_toFallClass : Local.IsLocal toFallClass :=
  isLocal_lift_cellHom fallChain hasMem_imageElement_fallChain
    (fun _ hx ↦ exists_pull_fallChain hx) eq_of_pull_fallChain

end CobordismProgram.Chains

end
