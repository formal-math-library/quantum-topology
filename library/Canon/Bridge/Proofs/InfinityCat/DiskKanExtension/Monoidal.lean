/-
Sections with colimit cocones invert coCartesian edges.
-/
import Canon.Bridge.Proofs.InfinityCat.CylinderEnds
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Existence
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Base
import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# Sections with colimit cocones invert coCartesian edges

Let a section over a coCartesian fibration `π : X ⟶ N(Fin_*)` have colimit cocones on the slices
on the vertices with a property and invert equivalences and the coCartesian edges between such
vertices.  It inverts an edge which has a cylinder between cofinal families in the slices over its
ends.  If every map to `⟨1⟩` has such lifts at every vertex, it inverts all coCartesian edges, as
the components of its values are those of their composites with the projections to `⟨1⟩`.

See more: Lurie, *Higher algebra*, proof of Theorem 5.5.2.5.

## Main definitions and results

* `InfinityCat.DiskKanExtension.HasCofinalCylinder`
* `InfinityCat.DiskKanExtension.inverts_of_isCoCartesianEdge`
* `InfinityCat.DiskKanExtension.isSymMonFunctor_of_hasCofinalCylinder`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.Rectification (idPart toSegalNerve)
open Canon (SegalGamma)
open Canon.RelativeExtension

noncomputable section

namespace InfinityCat.DiskKanExtension

variable {X : SSet.{u}} (π : X ⟶ NFin.{u}) (P : X _⦋0⦌ → Prop)

/-- The edge `e` *has a cofinal cylinder*: a family in the slice over `e` is cofinal at its
source and is joined, at its target, by coCartesian edges to a cofinal family. -/
def HasCofinalCylinder (e : X _⦋1⦌) : Prop :=
  ∃ (K : SSet.{u}) (T : K ⟶ overSimplex P e)
    (H : K ⊗ Δ[1] ⟶ (slice P (X.map (vertexMap (1 : Fin 2)).op e) : SSet.{u})),
    SSet.IsCofinal (T ≫ toSlice P e 0) ∧ ι₀ ≫ H = T ≫ toSlice P e 1 ∧
      SSet.IsCofinal (ι₁ ≫ H) ∧
      ∀ a, IsCoCartesianEdge π ((SSet.overVertex.forget _).app _
        (H.app (op ⦋1⦌) (K.σ 0 a, stdSimplex.objMk₁ 1)).1)

/-- A push which is cofinal gives a cofinal cylinder. -/
theorem hasCofinalCylinder_of_isPush {e : X _⦋1⦌}
    {r : (idPart π P (X.map (vertexMap (0 : Fin 2)).op e) : SSet.{u}) ⟶
      (idPart π P (X.map (vertexMap (1 : Fin 2)).op e) : SSet.{u})}
    (hr : IsPush π P e r) (hcof : SSet.IsCofinal r)
    (hi₀ : rightAnodyne (idPart π P (X.map (vertexMap (0 : Fin 2)).op e)).ι)
    (hi₁ : rightAnodyne (idPart π P (X.map (vertexMap (1 : Fin 2)).op e)).ι) :
    HasCofinalCylinder π P e := by
  obtain ⟨τ, H, hτ, h₀, h₁, hH⟩ := hr
  exact ⟨_, τ, H, hτ ▸ isCofinal_of_rightAnodyne hi₀, h₀,
    h₁ ▸ hcof.comp (isCofinal_of_rightAnodyne hi₁), hH⟩

variable {π P} {C : Canon.SymmetricMonoidalQuasicategory.{u}}
  (Ψ : PartialSection (π ≫ toSegalNerve) C.diagram fun {_} _ ↦ True)

/-- A section *inverts* an edge when its values there are equivalences over every object. -/
def Inverts (e : X _⦋1⦌) : Prop :=
  ∀ (c : SegalGamma) (h : (baseChain (π ≫ toSegalNerve) e).obj (Fin.last 1) ⟶ c),
    IsEquivalenceEdge_o (Edge.mk' (Ψ.val c (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) e h) trivial))

variable {Ψ}

/-- An edge with a cofinal cylinder is inverted by a section which has colimit cocones and inverts
the coCartesian edges between vertices with the property. -/
theorem inverts_of_hasCofinalCylinder
    (hcol : ∀ (x : X _⦋0⦌) (c : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) x ⟶ c),
      IsColimitCylinder (sliceCocone _ (P := P) Ψ x h) (vertexValue _ Ψ x h))
    (hW : ∀ e ∈ (X.fullSubcomplex_o P).obj (op ⦋1⦌), IsCoCartesianEdge π e → Inverts Ψ e)
    {e : X _⦋1⦌} (he : HasCofinalCylinder π P e) : Inverts Ψ e := by
  obtain ⟨K, T, H, h₀, hH₀, h₁, hH⟩ := he
  intro c h
  have : Quasicategory (C.diagram.obj c) := C.isQuasicategory c
  refine isEquivalenceEdge_val P Ψ e h T
    ((h₀.isColimitCylinder_precomp_iff (ι₁_comp_sliceCocone Ψ _ _)).2 (hcol _ c _)) ?_
  rw [← hH₀]
  let h' := restrictHom (π ≫ toSegalNerve) (vertexMap (1 : Fin 2)).op e ≫ h
  refine (isColimitCylinder_ends_iff H _ (ι₁_comp_sliceCocone Ψ _ h') fun a ↦ ?_).2
    ((h₁.isColimitCylinder_precomp_iff (ι₁_comp_sliceCocone Ψ _ h')).2 (hcol _ c h'))
  let σ := H.app (op ⦋1⦌) (K.σ 0 a, stdSimplex.objMk₁ 1)
  let z := (sliceCylinder (π ≫ toSegalNerve) h').app (op ⦋1⦌)
    (σ, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨k, hk⟩ : ∃ k, z = mk (π ≫ toSegalNerve) (m := op ⦋1⦌)
      ((SSet.overVertex.forget _).app _ σ.1) k := by
    have hc : SSet.overVertex.collapseMap ⦋1⦌ (stdSimplex.objEquiv
        ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))) =
        SSet.overVertex.initialFace ⦋1⦌ :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ if_pos (e := Fin.last _)
        (show (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).σ 0
          (stdSimplex.obj₀Equiv.symm 0))).toOrderHom i = 0 from rfl)))
    show ∃ k, (Canon.RelativeExtension.over (π ≫ toSegalNerve) c : SSet.{u}).map
      (SSet.overVertex.collapseMap ⦋1⦌ _).op _ = _
    rw [hc]
    exact ⟨_, map_mk _ _ _⟩
  exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (Ψ.val_congr hk trivial trivial).symm
    (hW _ (forget_mem P σ) (hH a) c k)

/-- If a section inverts the last two faces of a triangle, its value at the first one over their
common object is an equivalence. -/
theorem isEquivalenceEdge_val_δ_two (t : X _⦋2⦌) (h₀ : Inverts Ψ (X.δ 0 t))
    (h₁ : Inverts Ψ (X.δ 1 t)) {c : SegalGamma}
    (h : (baseChain (π ≫ toSegalNerve) t).obj (Fin.last 2) ⟶ c) :
    IsEquivalenceEdge_o (Edge.mk' (Ψ.val c (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) (X.δ 2 t)
      (restrictHom (π ≫ toSegalNerve) (SimplexCategory.δ (2 : Fin 3)).op t ≫ h)) trivial)) := by
  have : Quasicategory (C.diagram.obj c) := C.isQuasicategory c
  let T := Ψ.val c (mk (π ≫ toSegalNerve) (m := op ⦋2⦌) t h) trivial
  have hT : ∀ i : Fin 3, Ψ.val c (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) (X.δ i t)
      (restrictHom (π ≫ toSegalNerve) (SimplexCategory.δ i).op t ≫ h)) trivial =
        (C.diagram.obj c).δ i T := fun i ↦
    (Ψ.val_congr (map_mk _ _ _).symm trivial trivial).trans (Ψ.val_map _ _ trivial trivial)
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (hT 2).symm
    ((Canon.isEquivalenceEdge_triangle T ?_).2 ?_)
  · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (hT 0) (h₀ c _)
  · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (hT 1) (h₁ c _)

/-- A section inverts an edge if its values there over `⟨1⟩` at all projections are
equivalences. -/
theorem inverts_of_proj {e : X _⦋1⦌}
    (h : ∀ j, IsEquivalenceEdge_o (Edge.mk' (Ψ.val (SegalGamma.mk 1)
      (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) e
        (SegalGamma.proj ((baseChain (π ≫ toSegalNerve) e).obj (Fin.last 1)).card j)) trivial))) :
    Inverts Ψ e := by
  have push : ∀ {c c' : SegalGamma} (a : c ⟶ c')
      (k : (baseChain (π ≫ toSegalNerve) e).obj (Fin.last 1) ⟶ c),
      (C.diagram.map a).app _ (Ψ.val c (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) e k) trivial) =
        Ψ.val c' (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) e (k ≫ a)) trivial := fun a k ↦
    (Ψ.val_push a _ trivial).symm.trans (Ψ.val_congr (overMap_mk a e k) _ trivial)
  let n := ((baseChain (π ≫ toSegalNerve) e).obj (Fin.last 1)).card
  have hid : IsEquivalenceEdge_o (Edge.mk' (Ψ.val (SegalGamma.mk n)
      (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) e (𝟙 _)) trivial)) := by
    refine (C.isEquivalenceEdge_iff_proj _).2 fun j ↦ ?_
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (h j)
    exact ((push (SegalGamma.proj n j) (𝟙 _)).trans (Ψ.val_congr
      (congrArg (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) e) (Category.id_comp _)) _ trivial)).symm
  intro c k
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
    (isEquivalenceEdge_mk'_app hid (C.diagram.map k))
  exact (push k (𝟙 _)).trans (Ψ.val_congr
    (congrArg (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) e) (Category.id_comp _)) _ trivial)

variable (hπ : IsCoCartesianFibration π)
  (hlift : ∀ (x : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ x →
    NFin.δ 0 f = NFin.pt 1 →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ Inverts Ψ e)

include hπ hlift in
/-- If enough edges to `⟨1⟩` are inverted, so is the component of a coCartesian edge at a
coordinate whenever the coCartesian edges over that coordinate are. -/
theorem isEquivalenceEdge_val_proj {e : X _⦋1⦌} (he : IsCoCartesianEdge π e)
    (j : Fin ((baseChain (π ≫ toSegalNerve) e).obj (Fin.last 1)).card)
    (hnext : ∀ r : X _⦋1⦌, IsCoCartesianEdge π r →
      π.app _ r = ComposableArrows.mk₁
        (FinPtd.ofSegal.{u}.map (SegalGamma.proj _ j)) → Inverts Ψ r) :
    IsEquivalenceEdge_o (Edge.mk' (Ψ.val (SegalGamma.mk 1)
      (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) e (SegalGamma.proj _ j)) trivial)) := by
  let B : ComposableArrows FinPtd.{u} 1 := π.app _ e
  let τ : ComposableArrows FinPtd.{u} 2 :=
    ComposableArrows.mk₂ (B.map' 0 1)
      (FinPtd.ofSegal.{u}.map (SegalGamma.proj _ j) : B.obj 1 ⟶ FinPtd.of 1)
  have hτ₂ : (NFin.{u}).δ (2 : Fin 3) (τ : NFin.{u} _⦋2⦌) = π.app _ e :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨h, hx, hf, hhcc, hinv⟩ := hlift (X.δ 1 e) ((NFin.{u}).δ (1 : Fin 3) (τ : NFin.{u} _⦋2⦌))
    ((SSet.δ_comp_δ_apply (S := NFin.{u}) (i := (1 : Fin 2)) (j := 1) le_rfl _).symm.trans
      ((congrArg ((NFin.{u}).δ 1) hτ₂).trans (SSet.δ_naturality_apply π 1 e).symm))
    (ComposableArrows.ext₀ rfl)
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex h hx τ hτ₂ hf.symm
  have hr : IsCoCartesianEdge π (X.δ 0 σ) := by
    exact IsCoCartesianEdge.of_triangle hπ.1 σ (hσ₂.symm ▸ he) (hσ₁.symm ▸ hhcc)
  have h₀ : Inverts Ψ (X.δ 0 σ) := hnext _ hr (by
    rw [SSet.δ_naturality_apply π 0 σ, hσ]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have key : ∀ (e' : X _⦋1⦌) (he' : X.δ 2 σ = e')
      (k : (baseChain (π ≫ toSegalNerve) σ).obj (Fin.last 2) ⟶ SegalGamma.mk 1)
      (φ : (baseChain (π ≫ toSegalNerve) e').obj (Fin.last 1) ⟶ SegalGamma.mk 1),
      restrictHom (π ≫ toSegalNerve) (SimplexCategory.δ (2 : Fin 3)).op σ ≫ k =
        eqToHom (congrArg (fun w ↦ (baseChain (π ≫ toSegalNerve) w).obj (Fin.last 1)) he') ≫ φ →
      IsEquivalenceEdge_o (Edge.mk' (Ψ.val (SegalGamma.mk 1)
        (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) e' φ) trivial)) := by
    rintro _ rfl k φ hφ
    have := isEquivalenceEdge_val_δ_two σ h₀ (hσ₁.symm ▸ hinv) k
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (Ψ.val_congr
      (congrArg (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) (X.δ 2 σ))
        (hφ.trans (Category.id_comp φ))) trivial trivial) this
  have hb : baseChain (π ≫ toSegalNerve) σ = τ ⋙ FinPtd.toSegal :=
    congrArg (fun b : ComposableArrows FinPtd.{u} 2 ↦ b ⋙ FinPtd.toSegal) hσ
  refine key e hσ₂ (eqToHom (Functor.congr_obj hb _)) _ ?_
  rw [restrictHom, Functor.congr_hom hb]
  have hm : (τ ⋙ FinPtd.toSegal).map (homOfLE (Fin.le_last ((SimplexCategory.δ
      (2 : Fin 3)).toOrderHom (Fin.last 1)))) =
        SegalGamma.proj ((baseChain (π ≫ toSegalNerve) e).obj (Fin.last 1)).card j := rfl
  erw [hm]
  have aux : ∀ {a b c d d' : SegalGamma} (f : c ⟶ d) (h₁ : a = b) (h₂ : b = c) (h₃ : d = d')
      (h₄ : d' = d) (h : a = c),
      (eqToHom h₁ ≫ eqToHom h₂ ≫ f ≫ eqToHom h₃) ≫ eqToHom h₄ = eqToHom h ≫ f := by
    intros
    subst_vars
    simp
  exact aux _ _ _ _ _ _

include hπ hlift in
/-- A section which inverts equivalences inverts all coCartesian edges once it inverts some lift
of every map to `⟨1⟩` at every vertex. -/
theorem inverts_of_isCoCartesianEdge
    (hequiv : ∀ e : X _⦋1⦌, IsEquivalenceEdge_o (Edge.mk' e) → Inverts Ψ e)
    {e : X _⦋1⦌} (he : IsCoCartesianEdge π e) : Inverts Ψ e := by
  have := hπ.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory X := quasicategory_of_innerFibration π
  have one : ∀ r : X _⦋1⦌, IsCoCartesianEdge π r →
      ((baseChain (π ≫ toSegalNerve) r).obj (Fin.last 1)).card = 1 → Inverts Ψ r := by
    intro r hr hcard
    refine inverts_of_proj fun j ↦ isEquivalenceEdge_val_proj hπ hlift hr j fun s hs hsπ ↦
      hequiv s (hs.isEquivalenceEdge hπ.1 (v := NFin.pt 1) (hsπ.trans ?_))
    have key : ∀ (n : ℕ) (i : Fin n), n = 1 →
        ComposableArrows.mk₁ (FinPtd.ofSegal.{u}.map (SegalGamma.proj n i)) =
          (nerve FinPtd.{u}).σ 0 (nerveEquiv.symm (FinPtd.of 1)) := by
      rintro _ i rfl
      obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ComposableArrows.ext₁ rfl rfl (funext fun (k : Fin 1) ↦ ?_)
      fin_cases k
      rfl
    exact key _ j hcard
  refine inverts_of_proj fun j ↦ isEquivalenceEdge_val_proj hπ hlift he j fun r hr hrπ ↦
    one r hr ?_
  exact (congrArg (fun b : ComposableArrows FinPtd.{u} 1 ↦ (b.obj 1).card) hrπ).trans rfl

omit hlift

section SymMon

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}
  {Φ : PartialSection (π ≫ toSegalNerve)
    (FinPtd.ofSegal.{u} ⋙ Rectification.straighten q) fun {_} _ ↦ True}

include hπ in
/-- A map over finite pointed sets whose section has colimit cocones on the slices, and which
sends the coCartesian edges between vertices with the property to coCartesian edges, is symmetric
monoidal when every map to `⟨1⟩` has, at every vertex, a lift with a cofinal cylinder. -/
theorem isSymMonFunctor_of_hasCofinalCylinder (hq : IsSymmetricMonoidal q)
    (hcol : ∀ (x : X _⦋0⦌) (c : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) x ⟶ c),
      IsColimitCylinder (sliceCocone _ (P := P) Φ x h) (vertexValue _ Φ x h))
    {g : X ⟶ Rectification.elements q} (hgq : (g ≫ Rectification.elementsToTotal q) ≫ q = π)
    (hg : AreNaturallyEquivalentOver
      (Rectification.relativeNerveBase (Rectification.straighten q))
      (g ≫ Rectification.elementsToRelativeNerve q)
      (Φ.toMap ≫ (Rectification.segalReindexIso (Rectification.straighten q)).hom))
    {g₀ : (X.fullSubcomplex_o P : SSet.{u}) ⟶ V}
    (hA : ∀ e : (X.fullSubcomplex_o P : SSet.{u}) _⦋1⦌,
      IsCoCartesianEdge π e.1 → IsCoCartesianEdge q (g₀.app _ e))
    (hgA : AreNaturallyEquivalentOver q
      ((X.fullSubcomplex_o P).ι ≫ g ≫ Rectification.elementsToTotal q) g₀)
    (hcyl : ∀ (x : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ x →
      NFin.δ 0 f = NFin.pt 1 → ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ π.app _ e = f ∧
        IsCoCartesianEdge π e ∧ HasCofinalCylinder π P e) :
    IsSymMonFunctor π q (g ≫ Rectification.elementsToTotal q) := by
  have hin := hq.isCoCartesianFibration.1
  have := hin
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hW : ∀ e ∈ (X.fullSubcomplex_o P).obj (op ⦋1⦌), IsCoCartesianEdge π e →
      Inverts (C := Rectification.symmetricMonoidal hq) Φ e := fun e he hcc c k ↦
    Rectification.isEquivalenceEdge_val_of_isCoCartesianEdge hq hg
      (AreNaturallyEquivalentOver.isCoCartesianEdge hin hgA.symm_of_nerve (e := ⟨e, he⟩)
        (hA ⟨e, he⟩ hcc)) k
  refine ⟨hgq, fun e he ↦ Rectification.isCoCartesianEdge_of_isEquivalenceEdge_val hq hg e ?_⟩
  refine inverts_of_isCoCartesianEdge (C := Rectification.symmetricMonoidal hq) hπ
    (fun x f h₁ h₀ ↦ ?_) (fun e he c k ↦ ?_) he
  · obtain ⟨e, hx, hf, hcc, hcy⟩ := hcyl x f h₁ h₀
    exact ⟨e, hx, hf, hcc, inverts_of_hasCofinalCylinder
      (C := Rectification.symmetricMonoidal hq) hcol hW hcy⟩
  · exact Rectification.isEquivalenceEdge_val_of_isCoCartesianEdge hq hg
      (isCoCartesianEdge_of_isEquivalenceEdge hin (isEquivalenceEdge_mk'_app he _)) k

end SymMon

end InfinityCat.DiskKanExtension
