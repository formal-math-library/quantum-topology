import Canon.CobordismSingularities.Structured.Proofs.Collar.BaseExcision
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassRestrict

/-!
# Class configurations along a deformation of the frames

Let the frames over a subset `V` of the base deform equivariantly, staying over `V`, into those
over a subset `A ⊆ V`, keeping those over `A` there.  The classes of the frames over `V` are the
classes over `V`, and the deformation keeps class configurations at all times, so the class
configurations over `A` include by a weak equivalence in those over `V`, also without wall.

## Main results

* `CobordismSingularities.Collar.isWeakEquivalence_homOfLE_overBase`: for a kept class.
* `CobordismSingularities.Collar.isLocal_classConfigSub_of_deformation`,
  `isLocal_classLowerSub_of_deformation`: the inclusions are local.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open CobordismLow.Opens (fieldBord fieldBordMap fieldBordMap_injective value mapValue atTime)
open CobordismLow (inclPoint inclPoint_smul overSet)
open CobordismSingularities.Excision
open scoped unitInterval

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow (Local.Sub Local.Index Local.IsLocal Local.isLocal_of_levelwise
  Local.Sub.homOfLE Local.Sub.restrictMap Local.Sub.MapsInto)

section Transfer

variable {N : ℕ} {F G : CobordismLow.Local.Diagram N}

/-- An inclusion of subdiagrams which a map carries isomorphically to a second one is a weak
equivalence when the second is one. -/
theorem isWeakEquivalence_homOfLE_of_isIso (φ : F ⟶ G) {a a' : Local.Sub F} {b b' : Local.Sub G}
    (h : Local.Sub.MapsInto φ a b) (h' : Local.Sub.MapsInto φ a' b') (ha : a ≤ a') (hb : b ≤ b')
    [IsIso (Local.Sub.restrictMap φ a b h)] [IsIso (Local.Sub.restrictMap φ a' b' h')]
    (i : Local.Index N) (hwe : HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE ha).app i)) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE hb).app i) := by
  have hsq := congrArg (fun ψ ↦ ψ.app i)
    (CobordismLow.Local.Sub.homOfLE_restrictMap φ h h' ha hb)
  simp only [NatTrans.comp_app] at hsq
  rw [← IsIso.inv_comp_eq] at hsq
  rw [← hsq]
  exact (isWeakEquivalence_of_isIso _).comp (hwe.comp (isWeakEquivalence_of_isIso _))

end Transfer

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {P B : Type} [TopologicalSpace P]
  [TopologicalSpace B] [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] {π : C(P, B)}
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u)
  {A V : Set B} (hAV : A ⊆ V) {L : I × {p : P // π p ∈ V} → P} (hLc : Continuous L)
  (hL : ∀ t (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (p : P) (hp : π p ∈ V)
    (hgp : π (g • p) ∈ V), L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩))
  (hV : ∀ q, π (L q) ∈ V) (h₀ : ∀ p, L (0, p) = p.1) (h₁ : ∀ p, π (L (1, p)) ∈ A)
  (hA : ∀ q, π q.2.1 ∈ A → π (L q) ∈ A)

/-- The deformation, inside the frames over `V`. -/
def overDeform : C(I × (overSet π hπ V), (overSet π hπ V)) :=
  ⟨fun q ↦ ⟨L (q.1, ⟨q.2.1, q.2.2⟩), hV _⟩, (hLc.comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk fun q ↦ q.2.2))).subtype_mk _⟩

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
include hL in
/-- The deformation inside the frames over `V` is equivariant. -/
theorem overDeform_smul (t : I) (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (x : overSet π hπ V) :
    overDeform hπ hLc hV (t, g • x) = g • overDeform hπ hLc hV (t, x) :=
  Subtype.ext (hL t g x.1 x.2 ((hπ g x.1).symm ▸ x.2))

include hAV h₀ h₁ hA in
/-- **Classes along a deformation.** A class of families with classes as values which maps from
the frames over `V` reflect, and which the deformation there keeps, includes by a weak equivalence
over `A` in itself over `V`. -/
theorem isWeakEquivalence_homOfLE_overBase {W : Local.Sub (fieldBord (classType X P))}
    {W' : Local.Sub (fieldBord (classType X (overSet π hπ V)))}
    (hinto : Local.Sub.MapsInto
      (fieldBordMap (mapClass (inclPoint (overSet π hπ V)) (inclPoint_smul _))
        (isAdmissible_mapClass _ _)) W' W)
    (hrefl : ∀ {d : Local.Index n} {l : SimplexCategoryᵒᵖ}
      (τ : ((fieldBord (classType X (overSet π hπ V))).obj d).obj l),
      W.Mem (((fieldBordMap (mapClass (inclPoint (overSet π hπ V)) (inclPoint_smul _))
        (isAdmissible_mapClass _ _)).app _).app l τ) → W'.Mem τ)
    (hdef : DeformsInto (mapClassFamily (X := X) (overDeform hπ hLc hV)
        (overDeform_smul hπ hLc hL hV)) (isAdmissible_mapClassFamily _ _) W' W')
    (i : Local.Index n) :
    HigherCat.IsWeakEquivalence
      ((Local.Sub.homOfLE (overBase_mono (classPointBase π hπ) W hAV)).app i) := by
  let ι := mapClass (X := X) (inclPoint (overSet π hπ V)) (inclPoint_smul _)
  let base' := (classPointBase (X := X) π hπ).comp ι
  have hW' : overBase base' W' A ≤ W' := fun _ _ _ hz ↦ hz.1
  have hAA : DeformsInto (mapClassFamily (X := X) (overDeform hπ hLc hV)
      (overDeform_smul hπ hLc hL hV)) (isAdmissible_mapClassFamily _ _)
      (overBase base' W' A) (overBase base' W' A) := fun {_ _} z u hz ↦ by
    refine ⟨hdef z u hz.1, fun p ↦ ?_⟩
    have hp : base' (value z p) ∈ A := hz.2 p
    show base' (mapClassFamily (overDeform hπ hLc hV) (overDeform_smul hπ hLc hL hV)
      (u p.1.2, value z p)) ∈ A
    obtain ⟨w, x, e⟩ := exists_classMk_eq (value z p)
    rw [← e] at hp ⊢
    exact hA (u p.1.2, ⟨x.1, x.2⟩) hp
  have hwe := isWeakEquivalence_homOfLE_of_deformation hW' hAA hdef
    (fun x ↦ by
      obtain ⟨w, u, rfl⟩ := exists_classMk_eq x
      exact congrArg (classMk w) (Subtype.ext (h₀ _)))
    (fun {_ _} z hz ↦ ⟨DeformsInto.mapsInto hdef 1 z hz, fun p ↦ by
      obtain ⟨w, x, e⟩ := exists_classMk_eq (value z p)
      show base' (mapClassFamily (overDeform hπ hLc hV) (overDeform_smul hπ hLc hL hV)
        (1, value z p)) ∈ A
      rw [← e]
      exact h₁ _⟩) i
  let φ := fieldBordMap ι (isAdmissible_mapClass (inclPoint (overSet π hπ V)) (inclPoint_smul _))
  have hiA : Local.Sub.MapsInto φ (overBase base' W' A) (overBase (classPointBase π hπ) W A) :=
    fun {_ _} z hz ↦ ⟨hinto z hz.1, hz.2⟩
  have hiV : Local.Sub.MapsInto φ W' (overBase (classPointBase π hπ) W V) :=
    fun {_ _} z hz ↦ ⟨hinto z hz, fun _ ↦ classPointBase_mapClass_mem hπ V _⟩
  have hinj : ∀ {d : Local.Index n} {l : SimplexCategoryᵒᵖ},
      Function.Injective ((φ.app d).app l) :=
    fun {_ _} ↦ fieldBordMap_injective ι _
      (mapClassFun_injective (inclPoint_smul _) Subtype.val_injective)
  have hsurj : ∀ {d : Local.Index n} {l : SimplexCategoryᵒᵖ}
      (z : ((fieldBord (classType X P)).obj d).obj l),
      (overBase (classPointBase π hπ) W V).Mem z → ∃ y, W'.Mem y ∧ (φ.app d).app l y = z := by
    intro d l z hz
    obtain ⟨τ, hτ⟩ := exists_mapValue_eq hπ V
      (z : StructuredFamily (fieldStructure (classType X P)) _ _ _) hz.2
    exact ⟨τ, hrefl τ ((congrArg (fun w ↦ W.Mem w) hτ).mpr hz.1), hτ⟩
  have : IsIso (Local.Sub.restrictMap φ W' (overBase (classPointBase π hπ) W V) hiV) :=
    CobordismLow.Local.Sub.isIso_lift (W'.ι ≫ φ) _ (fun z ↦ hiV z.1 z.2)
      (fun {_ _} _ _ e ↦ Subtype.ext (hinj e)) fun z hz ↦
      let ⟨y, hy, e⟩ := hsurj z hz
      ⟨⟨y, hy⟩, e⟩
  have : IsIso (Local.Sub.restrictMap φ (overBase base' W' A)
      (overBase (classPointBase π hπ) W A) hiA) :=
    CobordismLow.Local.Sub.isIso_lift ((overBase base' W' A).ι ≫ φ) _ (fun z ↦ hiA z.1 z.2)
      (fun {_ _} _ _ e ↦ Subtype.ext (hinj e)) fun z hz ↦
      let ⟨y, hy, e⟩ := hsurj z (overBase_mono _ W hAV z hz)
      ⟨⟨y, hy, fun p ↦ by
        subst e
        exact hz.2 p⟩, e⟩
  exact isWeakEquivalence_homOfLE_of_isIso φ hiA hiV hW' _ i hwe

include hLc hL hV h₀ h₁ hA in
/-- **Class configurations pass along deformations of the frames.** -/
theorem isLocal_classConfigSub_of_deformation :
    Local.IsLocal
      (Local.Sub.homOfLE (overBase_mono (classPointBase π hπ) (classConfigSub X P) hAV)) :=
  Local.isLocal_of_levelwise fun i ↦ isWeakEquivalence_homOfLE_overBase hπ hAV hLc hL hV h₀ h₁ hA
    (mapsInto_classConfigSub _ _)
    (fun _ h ↦ IsClassConfig.of_mapValue _ (inclPoint_smul _) Subtype.val_injective h)
    (deformsInto_classConfigSub _ (overDeform_smul hπ hLc hL hV)) i

include hLc hL hV h₀ h₁ hA in
/-- **Class configurations without wall pass along deformations of the frames.** -/
theorem isLocal_classLowerSub_of_deformation :
    Local.IsLocal
      (Local.Sub.homOfLE (overBase_mono (classPointBase π hπ) (classLowerSub X P) hAV)) :=
  Local.isLocal_of_levelwise fun i ↦ isWeakEquivalence_homOfLE_overBase hπ hAV hLc hL hV h₀ h₁ hA
    (mapsInto_classLowerSub _ _)
    (fun τ h ↦ ⟨IsClassConfig.of_mapValue _ (inclPoint_smul _) Subtype.val_injective h.1, fun p ↦
      (classCodim_mapClassFun (inclPoint_smul (overSet π hπ V)) (value τ p)).symm.trans_le
        (h.2 p)⟩)
    (deformsInto_classLowerSub _ (overDeform_smul hπ hLc hL hV)) i

end CobordismSingularities.Collar
