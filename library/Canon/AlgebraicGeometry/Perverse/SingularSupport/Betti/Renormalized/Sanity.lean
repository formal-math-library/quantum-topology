import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Compact.Sanity
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Renormalized
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Immersion
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.AllSheaves
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.RepresentationTheory.Rep.Basic

namespace SingularSupportBettiRenormalizedSanity

universe w v u u'

open ComplementaryLemmas CategoryTheory Limits AlgebraicGeometry MicrolocalSheafTheory ZeroObject
  SingularSupportBettiCompactSanity

variable {k : Type u} [Field k]

/-- The empty set is conical Lagrangian. -/
theorem isConicalLagrangian_empty {X : Over (Spec (.of k))} :
    IsConicalLagrangian (∅ : Set (CotangentVector X)) :=
  ⟨fun _ h => h.elim, PEmpty, fun j => j.elim, fun j => j.elim, locallyFinite_of_finite _,
    fun j => j.elim, by simp⟩

section Compact

variable {e : Type} [Field e] {X : Over (Spec (.of ℂ))}
  [HasDerivedCategory.{w}
    (TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom)))]
  {F : Scheme.AllSheaves.{w} e X.left X.hom}

/-- Degenerate case: `Shv^B_∅(X)` consists of zero objects (a compact Betti sheaf with empty
singular support is `0`), for `X` locally of finite type.
Catalogue: rt-def-compact-betti-sheaves-shv-b. -/
theorem isZero_of_mem_compactWithSingSupp_empty [LocallyOfFiniteType X.hom]
    (hF : BettiSheafTheory.compactWithSingSupp e ⟨∅, isConicalLagrangian_empty⟩ F) : IsZero F :=
  AllSheaves.singSupp_eq_empty_iff.1 (Set.subset_empty_iff.1 hF.1)

/-- Degenerate case: a zero object is a compact Betti sheaf, for every conical Lagrangian `Λ`.
Catalogue: rt-def-compact-betti-sheaves-shv-b. -/
theorem mem_compactWithSingSupp_of_isZero
    (Λ : {Λ : Set (CotangentVector X) // IsConicalLagrangian Λ})
    (hF : IsZero F) : BettiSheafTheory.compactWithSingSupp e Λ F :=
  ⟨(AllSheaves.singSupp_eq_empty_of_isZero hF).subset.trans (Set.empty_subset _),
    isHomCoproductCompact_of_isZero (IsZero.of_full_of_faithful_of_isZero
      (BettiSheafTheory.withSingSupp e Λ).ι _ hF)⟩

end Compact

/-- The extension agrees with the constructible t-structure on compact objects (aisle): a
compact object perverse-`≤ n` lies in `Shv(X)^{≤ n}`. Catalogue: rt-con-perverse-t-structure. -/
theorem perverseLE_of_compact (P : MicrolocalSheafTheory.{w, v, u} k)
    (X : Over (Spec (.of k))) (n : ℤ)
    {G : P.Shv X} (hc : IsHomCoproductCompact G) (hG : (P.tStructure X).le n G) :
    P.perverseLE X n G := fun _ hH g =>
  hH hc (by rwa [add_sub_cancel_right]) g

/-- The co-aisle contains the theory's co-aisle: `t^{≥ n} ⊆ Shv(X)^{≥ n}` (a compact object
`≤ n - 1` maps to zero into anything `≥ n`). Catalogue: rt-con-perverse-t-structure. -/
theorem ge_le_perverseGE (P : MicrolocalSheafTheory.{w, v, u} k)
    (X : Over (Spec (.of k))) (n : ℤ) :
    (P.tStructure X).ge n ≤ P.perverseGE X n := fun F hF G _ hG g => by
  have : (P.tStructure X).IsLE G (n - 1) := ⟨hG⟩
  have : (P.tStructure X).IsGE F n := ⟨hF⟩
  exact (P.tStructure X).zero g (n - 1) n

/-- Non-instance: a compact object perverse-`≤ n - 1` lying in `Shv(X)^{≥ n}` is zero.
Catalogue: rt-con-perverse-t-structure. -/
theorem isZero_of_compact_of_perverseGE (P : MicrolocalSheafTheory.{w, v, u} k)
    (X : Over (Spec (.of k))) (n : ℤ) {G : P.Shv X} (hc : IsHomCoproductCompact G)
    (hG : (P.tStructure X).le (n - 1) G)
    (hGE : P.perverseGE X n G) : IsZero G :=
  (IsZero.iff_id_eq_zero G).2 (hGE hc hG (𝟙 G))

section Perverse

open SheavesOnStack

variable {P : MicrolocalSheafTheory.{w, v, u} k} [SheafFamily P] {𝒳 : ArtinStack (Spec (.of k))}

/-- `Perv_N(Y) ⊆ Shv_N(Y)`. Catalogue: rt-def-perverse-sheaves-singular-support-n-stack. -/
theorem perverseWithSingSupp_le_withSingSupp (N : ArtinStack.ConicalSubset 𝒳) :
    perverseWithSingSupp (P := P) N ≤ withSingSupp N :=
  inf_le_left.trans inf_le_left

/-- Perverse sheaves are constructible: an infinite sum of copies of one of them is none.
Catalogue: rt-def-perverse-sheaves-singular-support-n-stack. -/
theorem perverseWithSingSupp_le_constructible (N : ArtinStack.ConicalSubset 𝒳) :
    perverseWithSingSupp (P := P) N ≤ constructible :=
  inf_le_left.trans inf_le_right

/-- The shift is the total relative dimension: for `F ∈ Perv_N(Y)` and a chart `f : S → U`
smooth of relative dimension `d`, with `U → Y` of relative dimension `e` (that of `src : R → U`),
`f^!F[-(d + e)]` is perverse. Catalogue: rt-def-perverse-sheaves-singular-support-n-stack. -/
theorem perverse_shift_of_smoothOfRelativeDimension (N : ArtinStack.ConicalSubset 𝒳)
    {F : P.SheavesOnStack 𝒳} (hF : perverseWithSingSupp N F) {S : Over (Spec (.of k))}
    [IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳) (d e : ℕ) [SmoothOfRelativeDimension d f.left]
    [SmoothOfRelativeDimension e 𝒳.src] : (P.perverseLE S 0 ⊓ P.perverseGE S 0)
      (((upperShriek f).obj F)⟦-((d + e : ℕ) : ℤ)⟧) := by
  have : SmoothOfRelativeDimension d (pullback.snd f.left 𝒳.tgt) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
      (IsPullback.of_hasPullback f.left 𝒳.tgt) inferInstance
  exact hF.2 S f (d + e) (SmoothOfRelativeDimension.smooth d f.left) inferInstance

/-- Degenerate case: `0 ∈ Perv_N(Y)` for every `N` (every shifted chart pullback of `0` is zero,
hence in the heart). Catalogue: rt-def-perverse-sheaves-singular-support-n-stack. -/
theorem zero_mem_perverseWithSingSupp (N : ArtinStack.ConicalSubset 𝒳) :
    perverseWithSingSupp (P := P) N 0 := by
  refine ⟨⟨withSingSupp_of_isZero N (isZero_zero _), fun S _ f _ =>
    isHomCoproductCompact_of_isZero (isZero_iff_forall_isZero_upperShriek.1 (isZero_zero _) S f)⟩,
    fun S _ f d _ _ => ?_⟩
  have hZ : IsZero (((upperShriek (P := P) f).obj 0)⟦-(d : ℤ)⟧) := (shiftFunctor _ _).map_isZero
    (isZero_iff_forall_isZero_upperShriek.1 (isZero_zero _) S f)
  exact ⟨fun _ _ _ => hZ.eq_of_src _ _, fun _ _ _ _ => hZ.eq_of_tgt _ _⟩

end Perverse

section Accessible

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `H_c ∩ H^♥ ⊆ H^access`. Catalogue: rt-def-accessible-subcategory-h-access. -/
theorem heart_inf_compact_le_accessible (t : Triangulated.TStructure C) :
    (t.heart ⊓ fun X => IsHomCoproductCompact X) ≤ t.accessible :=
  le_sInf fun _ hQ => hQ.1

/-- Degenerate case: if `H_c ∩ H^♥` consists of zero objects, so does `H^access` (it is generated
by `H_c ∩ H^♥`, not by `H_c` or by `H^♥`). Catalogue: rt-def-accessible-subcategory-h-access. -/
theorem isZero_of_mem_accessible (t : Triangulated.TStructure C)
    (h : ∀ X, t.heart X → IsHomCoproductCompact X → IsZero X) {X : C} (hX : t.accessible X) :
    IsZero X := by
  have hT : ObjectProperty.IsTriangulated (fun Y => IsZero Y : ObjectProperty C) :=
    { exists_zero := ⟨_, isZero_zero C, isZero_zero C⟩
      isStableUnderShiftBy := fun a => ⟨fun Y hY => (shiftFunctor C a).map_isZero hY⟩
      ext₂' := fun T hT h₁ h₃ =>
        ⟨T.obj₂, Pretriangulated.Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃, ⟨Iso.refl _⟩⟩ }
  have hQ : (fun Y => IsZero Y : ObjectProperty C) ∈ {Q : ObjectProperty C |
      (t.heart ⊓ fun X => IsHomCoproductCompact X) ≤ Q ∧ Q.IsClosedUnderIsomorphisms ∧
      Q.IsTriangulated ∧ ∀ J : Type v, Q.IsClosedUnderColimitsOfShape (Discrete J)} :=
    ⟨fun Y hY => h Y hY.1 hY.2, ⟨fun e hY => hY.of_iso e.symm⟩, hT,
      fun J => ⟨fun Y ⟨c⟩ => (IsZero.iff_id_eq_zero Y).2
        (c.isColimit.hom_ext fun j => (c.prop_diag_obj j).eq_of_src _ _)⟩⟩
  exact sInf_le hQ X hX

/-- `H^access` is closed under the shifts `[n]`, `n ∈ ℤ` (it is a localizing subcategory, though
its generators `H_c ∩ H^♥` are not shift-closed).
Catalogue: rt-def-accessible-subcategory-h-access. -/
theorem accessible_shift (t : Triangulated.TStructure C) {X : C} (hX : t.accessible X) (n : ℤ) :
    t.accessible (X⟦n⟧) :=
  (le_sInf fun Q hQ Y (hY : Y = X⟦n⟧) => by
    have := hQ.2.2.1
    exact hY ▸ ObjectProperty.le_shift Q n X (sInf_le hQ X hX) : (· = X⟦n⟧) ≤ t.accessible) _ rfl

section Oracle

attribute [local instance] HasDerivedCategory.standard

/-- Test (not proved; AGKRRV Example 1.7.8): for `H = Rep(G)`, `G` a finite group (an algebraic
group of finite type) over `k` of characteristic `0`, `H^access = H`: the accessible part of the
standard t-structure on `D(Rep_k G)` is everything. True (`Rep_k G` is semisimple, so every
complex is a coproduct of shifts of simples, which are compact and in the heart); the proof needs
compactness of finite-dimensional representations in `D(Rep_k G)` and the splitting of complexes,
neither in Mathlib. Catalogue: rt-def-accessible-subcategory-h-access. -/
def RepAccessibleEqTop (k : Type u) [Field k] [CharZero k] (G : Type u) [Group G] [Finite G] :
    Prop :=
  (DerivedCategory.TStructure.t :
    Triangulated.TStructure (DerivedCategory (Rep.{u} k G))).accessible = ⊤

/-- Test (not proved; AGKRRV Example 1.7.8 at the trivial group): `Vect_k^access = Vect_k`,
the accessible part of the standard t-structure on `D(k)` is everything.
Catalogue: rt-def-accessible-subcategory-h-access. -/
def VectAccessibleEqTop (k : Type u) [Field k] : Prop :=
  (DerivedCategory.TStructure.t :
    Triangulated.TStructure (DerivedCategory (ModuleCat.{u} k))).accessible = ⊤

end Oracle

end Accessible

section QuasiCompactOpen

variable {S : Scheme.{u}} (𝒳 : ArtinStack S)

/-- A quasi-compact open substack `V ⊆ U` is `R`-invariant: if the target of an arrow `r` lies in
`V`, so does its source. Catalogue:
rt-def-renormalized-accessible-singular-support-categories-non-quas. -/
theorem src_mem_of_tgt_mem (V : 𝒳.QuasiCompactOpen) {r : 𝒳.arr}
    (hr : 𝒳.tgt r ∈ (V.1 : Set 𝒳.obj)) : 𝒳.src r ∈ (V.1 : Set 𝒳.obj) := by
  have h : r ∈ 𝒳.tgt ⁻¹' (V.1 : Set 𝒳.obj) := hr
  rw [← V.2.1] at h
  exact h

/-- The atlas `U` itself is a quasi-compact open substack iff `Y` is quasi-compact (the orbit
clause matches `ArtinStack.IsQuasiCompact`). Catalogue:
rt-def-renormalized-accessible-singular-support-categories-non-quas. -/
theorem exists_quasiCompactOpen_top_iff :
    (∃ V : 𝒳.QuasiCompactOpen, V.1 = ⊤) ↔ 𝒳.IsQuasiCompact := by
  constructor
  · rintro ⟨⟨V, -, W, -, hW, hcov⟩, rfl⟩
    exact ⟨W, hW, fun x => hcov x trivial⟩
  · rintro ⟨W, hW, hcov⟩
    exact ⟨⟨⊤, rfl, W, le_top, hW, fun x _ => hcov x⟩, rfl⟩

/-- Degenerate case: the empty open is a quasi-compact open substack. Catalogue:
rt-def-renormalized-accessible-singular-support-categories-non-quas. -/
theorem exists_quasiCompactOpen_bot : ∃ V : 𝒳.QuasiCompactOpen, V.1 = ⊥ :=
  ⟨⟨⊥, rfl, ⊥, le_rfl, by simp only [TopologicalSpace.Opens.coe_bot, isCompact_empty],
    fun x hx => hx.elim⟩, rfl⟩

end QuasiCompactOpen

section Restriction

open SheavesOnStack

variable {P : MicrolocalSheafTheory.{w, v, u} k} [SheafFamily P] {𝒳 : ArtinStack (Spec (.of k))}
  (ρ : QuasiCompactRestriction 𝒳) (N : ArtinStack.ConicalSubset 𝒳)

/-- An object of `Shv_N(Y)^access` restricts into `Shv_{N_V}(Y_V)^access` on every quasi-compact
open substack. Catalogue: rt-def-renormalized-accessible-singular-support-categories-non-quas. -/
theorem restrict_mem_accessible {F : P.SheavesOnStack 𝒳} (hF : ρ.accessible N F)
    (V : 𝒳.QuasiCompactOpen) :
    accessible (ρ.isQuasiCompact V) (ρ.restrictCone V N) ((ρ.restrict V).obj F) :=
  hF.2 V

/-- `Shv_N(Y)^access ⊆ Shv_N(Y)` (F.16).
Catalogue: rt-def-renormalized-accessible-singular-support-categories-non-quas. -/
theorem accessible_le_withSingSupp : ρ.accessible (P := P) N ≤ withSingSupp N :=
  inf_le_left

/-- The `!`-pullback along a chart with image in `V` is determined by the restriction to `Y_V`.
Catalogue: rt-def-renormalized-accessible-singular-support-categories-non-quas. -/
theorem exists_upperShriek_eq_of_range_subset (V : 𝒳.QuasiCompactOpen)
    {S : Over (Spec (.of k))} [IsAffine S.left] (g : S ⟶ ArtinStack.atlas 𝒳)
    (hg : Set.range g.left ⊆ (V.1 : Set 𝒳.obj)) :
    ∃ g' : S ⟶ ArtinStack.atlas (ρ.stack V), g' ≫ ArtinStack.atlasMap (ρ.incl V) = g ∧
      upperShriek (P := P) g = ρ.restrict V ⋙ upperShriek g' := by
  have := ρ.isOpenImmersion V
  have h : IsOpenImmersion.lift (ρ.incl V).obj g.left (by rw [ρ.range_incl V]; exact hg) ≫
      (ρ.incl V).obj = g.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨g', rfl⟩ : ∃ g', g' ≫ ArtinStack.atlasMap (ρ.incl V) = g :=
    ⟨Over.homMk _ ((congrArg (_ ≫ ·) (Over.w (ArtinStack.atlasMap (ρ.incl V))).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Over.w g)))),
      Over.OverMorphism.ext h⟩
  exact ⟨g', rfl, (pullback_comp_upperShriek g' (ρ.incl V)).symm⟩

/-- Degenerate case: `0 ∈ Shv_N(Y)^access`.
Catalogue: rt-def-renormalized-accessible-singular-support-categories-non-quas. -/
theorem zero_mem_accessible : ρ.accessible (P := P) N 0 :=
  ⟨withSingSupp_of_isZero N (isZero_zero _), fun V => by
    obtain ⟨_, _⟩ := exists_isTriangulated_pullback P (ρ.incl V)
    exact ObjectProperty.prop_of_isZero _ ((ρ.restrict V).map_isZero (isZero_zero _))⟩

/-- `Shv_N(Y)^access` is closed under the shifts `[n]`, `n ∈ ℤ`.
Catalogue: rt-def-renormalized-accessible-singular-support-categories-non-quas. -/
theorem quasiCompactRestriction_accessible_shift {F : P.SheavesOnStack 𝒳} (hF : ρ.accessible N F)
    (n : ℤ) : ρ.accessible N (F⟦n⟧) :=
  ⟨ObjectProperty.le_shift _ n F hF.1, fun V => by
    obtain ⟨_, _⟩ := exists_isTriangulated_pullback P (ρ.incl V)
    exact ObjectProperty.prop_of_iso _ (((ρ.restrict (P := P) V).commShiftIso n).app F).symm
      (ObjectProperty.le_shift _ n _ (hF.2 V))⟩

/-- Characterisation (F.16): `Shv_N(Y)^access ⊆ Shv_N(Y) = lim_U Shv_N(U)`.
Catalogue: rt-def-singular-support-category-non-quasi-compact-stack. -/
theorem accessible_le_qcWithSingSupp : ρ.accessible (P := P) N ≤ ρ.withSingSupp N :=
  fun _ hF V => (hF.2 V).1

/-- Degenerate case: `0 ∈ Shv_N(Y)` for every `N`.
Catalogue: rt-def-singular-support-category-non-quasi-compact-stack. -/
theorem zero_mem_qcWithSingSupp : ρ.withSingSupp (P := P) N 0 :=
  accessible_le_qcWithSingSupp ρ N _ (zero_mem_accessible ρ N)

/-- Degenerate case: over an algebraically closed field an object of `Shv_∅(Y)` restricts to `0` on
every quasi-compact open substack (fails if only some restriction is tested).
Catalogue: rt-def-singular-support-category-non-quasi-compact-stack. -/
theorem isZero_restrict_of_withSingSupp_empty [IsAlgClosed k] [LocallyOfFiniteType 𝒳.toBase]
    (hN : N.1 = ∅) {F : P.SheavesOnStack 𝒳} (hF : ρ.withSingSupp N F) (V : 𝒳.QuasiCompactOpen) :
    IsZero ((ρ.restrict V).obj F) :=
  isZero_of_forall_smooth fun S _ f hf => by
    have h := hF V S f hf
    rw [ρ.restrictCone_coe, hN] at h
    simp only [MicrolocalSheafTheory.codiffImage, Set.preimage_empty,
      Set.image_empty, Set.subset_empty_iff] at h
    have := ρ.isOpenImmersion V
    have : LocallyOfFiniteType S.hom := by
      rw [← Over.w (f ≫ ArtinStack.atlasMap (ρ.incl V))]
      exact inferInstanceAs (LocallyOfFiniteType ((f.left ≫ (ρ.incl V).obj) ≫ 𝒳.toBase))
    exact P.isZero_of_singSupp_eq_empty h

end Restriction

section Lagrangian

open MicrolocalSheafTheory

variable {Y : Over (Spec (.of k))}

/-- Degenerate case: `∅ ⊆ T*Y` is Lagrangian when every point of `Y` has a Zariski neighbourhood
that is a closed subscheme of a smooth scheme (only locally: one global embedding is not required).
Catalogue: rt-def-lagrangian-subset-cotangent-stack. -/
theorem isLagrangian_empty (hY : ∀ y : Y.left, ∃ (U Y' : Over (Spec (.of k))) (i : U ⟶ Y)
      (j : U ⟶ Y'), IsOpenImmersion i.left ∧ y ∈ Set.range i.left ∧ IsClosedImmersion j.left ∧
        Smooth Y'.hom) : IsLagrangian (∅ : Set (CotangentVector Y)) := fun y => by
  obtain ⟨U, Y', i, j, hi, hy, hj, hY'⟩ := hY y
  refine ⟨U, Y', i, j, hi, hy, hj, hY', ?_⟩
  have h : codiffImage i (∅ : Set (CotangentVector Y)) = ∅ := by
    simp only [codiffImage, Set.preimage_empty, Set.image_empty]
  rw [IsLagrangianAlong, h, Set.preimage_empty, Set.image_empty]
  exact isConicalLagrangian_empty

/-- Non-instance: if some point of `Y` has no Zariski neighbourhood that is a closed subscheme of a
smooth scheme, no `N ⊆ T*Y` is Lagrangian.
Catalogue: rt-def-lagrangian-subset-cotangent-stack. -/
theorem not_isLagrangian_of_no_embedding (y : Y.left)
    (hy : ∀ (U Y' : Over (Spec (.of k))) (i : U ⟶ Y) (j : U ⟶ Y'), IsOpenImmersion i.left →
      y ∈ Set.range i.left → IsClosedImmersion j.left → ¬ Smooth Y'.hom)
    (N : Set (CotangentVector Y)) : ¬ IsLagrangian N := fun h => by
  obtain ⟨U, Y', i, j, hi, hyi, hj, hY', -⟩ := h y
  exact hy U Y' i j hi hyi hj hY'

/-- Non-instance: a single nonzero cotangent vector is not Lagrangian.
Catalogue: rt-def-lagrangian-subset-cotangent-stack. -/
theorem not_isLagrangian_singleton {v : CotangentVector Y} (hv : v.covector ≠ 0) {c : k}
    (hc : c ≠ 0) (hc' : c ≠ 1) : ¬ IsLagrangian {v} := fun h => by
  obtain ⟨U, Y', i, j, hi, hy, hj, -, hL, -⟩ := h v.point.image
  obtain ⟨y, ξ⟩ := v
  obtain ⟨u, rfl⟩ := RationalPoint.exists_comp_eq i hy
  obtain ⟨η, hη⟩ := codifferential_surjective j u (codifferential i u ξ)
  have h₁ : (⟨u ≫ j, η⟩ : CotangentVector Y') ∈ CotangentVectorAlong.vector (f := j) ''
      (CotangentVectorAlong.pullback ⁻¹' codiffImage i {⟨u ≫ i, ξ⟩}) :=
    ⟨⟨u, η⟩, ⟨⟨u, ξ⟩, rfl, CotangentVector.ext rfl (heq_of_eq hη.symm)⟩, rfl⟩
  obtain ⟨⟨u', η'⟩, ⟨⟨u'', ξ''⟩, hξ, h₂⟩, h₃⟩ := hL _ h₁ c hc
  have : Mono i := Over.mono_of_mono_left i
  obtain rfl : u'' = u := (cancel_mono i).1 (congrArg CotangentVector.point hξ)
  obtain rfl : ξ'' = ξ := eq_of_heq (CotangentVector.mk.inj hξ).2
  obtain rfl : u'' = u' := congrArg CotangentVector.point h₂
  obtain rfl : η' = c • η := eq_of_heq (CotangentVector.mk.inj h₃).2
  have h₄ : codifferential i u'' ξ'' = codifferential j u'' (c • η) :=
    eq_of_heq (CotangentVector.mk.inj h₂).2
  rw [map_smul, hη] at h₄
  have h₅ : (c - 1) • codifferential i u'' ξ'' = 0 := by rw [sub_smul, one_smul, ← h₄, sub_self]
  exact hv ((injective_iff_map_eq_zero _).1 (codifferential_bijective i u'').1 _
    ((smul_eq_zero.1 h₅).resolve_left (sub_ne_zero.2 hc')))

end Lagrangian

section CriticalCorrespondence

open MicrolocalSheafTheory

variable {M N : Over (Spec (.of k))} (f : M ⟶ N)

/-- `Y_f ⊆ (zero section of T*M) × T*N`: the `T*M`-component of a point of `Y_f` is a zero
covector. Catalogue: rt-con-subvariety-y-f-t-m-t-n-attached-morphism-f. -/
theorem fst_mem_zeroSection {x : CotangentVector M × CotangentVector N}
    (hx : x ∈ criticalCorrespondence f) : x.1 ∈ CotangentVector.zeroSection M := by
  obtain ⟨v, hv, rfl⟩ := hx
  exact hv

/-- If a function `g` on `N` is zero on `M`, its differential at `f(m)` is the `T*N`-component of a
point of `Y_f`; for `g = 0`, the zero covectors over the graph lie in `Y_f`.
Catalogue: rt-con-subvariety-y-f-t-m-t-n-attached-morphism-f. -/
theorem differential_mem_criticalCorrespondence (g : Γ(N.left, ⊤)) (hg : f.left.appTop g = 0)
    (m : RationalPoint M) :
    ((⟨m, 0⟩, CotangentVector.differential g (m ≫ f)) : CotangentVector M × CotangentVector N) ∈
      criticalCorrespondence f := by
  have h : codifferential f m (differentialAt g (m ≫ f) trivial) = 0 := by
    refine (codifferential_differentialAt f g m trivial).trans ?_
    change differentialAt (U := ⊤) (f.left.appTop g) m trivial = 0
    rw [hg]
    exact differentialAt_zero (U := ⊤) m trivial
  exact ⟨⟨m, differentialAt g (m ≫ f) trivial⟩, h,
    Prod.ext (CotangentVector.ext rfl (heq_of_eq h)) rfl⟩

end CriticalCorrespondence

end SingularSupportBettiRenormalizedSanity
