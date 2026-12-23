import Canon.Lemmas.Algebra.Homology.AcyclicClassKInjective
import Canon.Lemmas.Algebra.Homology.DerivedCategory.StabilisingTower
import Canon.Lemmas.Algebra.Homology.TruncationTower
import Canon.Lemmas.ClassicalLanglands.Fourier.ExtendAugmentation
import Canon.Lemmas.ClassicalLanglands.SectionsAcyclic
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian

/-!
# Čech complexes compute the transform of D-modules

For opens `V` of `Z` whose intersections meet the preimages of affine opens of `S` in affine opens,
`q_*` of the Čech complex of `DR(p^* M ⊗ P)` computes `R q_* DR(p^* M ⊗ P)` for every, possibly
unbounded, complex `M` of quasi-coherent `D_X`-modules: on sections over the preimage of an affine
open the Čech complexes of the truncations of `M` form a tower that stabilises in each degree and
computes the sections of K-injective resolutions.

## Main results

* `ClassicalLanglands.ConnectionAlong.quasiIso_relativePushforward_map_resolution`: the
  comparison.
* `ClassicalLanglands.ConnectionAlong.resolvedToCechResolved`,
  `ClassicalLanglands.ConnectionAlong.cechTransformToResolved`: the natural quasi-isomorphisms.
-/

universe u

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry DerivedGeometry

namespace ClassicalLanglands

/-- Sections over an open preserve countable products. -/
instance {Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (W : Opens Y) :
    PreservesLimitsOfShape (Discrete ℕ) (sectionsAt (R := R) W) := by
  change PreservesLimitsOfShape (Discrete ℕ) (SheafOfModules.forget.{u} R ⋙
    PresheafOfModules.toPresheaf R.obj ⋙ (evaluation _ _).obj (op W))
  infer_instance

section Opens

variable {Z S : Scheme.{u}} [Z.IsSeparated] (q : Z ⟶ S) {κ : Type} (V : κ → Z.Opens)

/-- The intersections of the opens meet the preimages of affine opens in affine opens. -/
def HasAffineMeets : Prop :=
  ∀ s : Finset κ, s.Nonempty → ∀ W : S.Opens, IsAffineOpen W → IsAffineOpen (s.inf V ⊓ q ⁻¹ᵁ W)

variable {q V}

omit [Z.IsSeparated] in
/-- The affine opens over affine opens of the base form a basis. -/
theorem isBasis_affineOpens_over (q : Z ⟶ S) :
    Opens.IsBasis {W : Z.Opens | IsAffineOpen W ∧
      ∃ W' : S.Opens, IsAffineOpen W' ∧ W ≤ q ⁻¹ᵁ W'} := by
  refine Opens.isBasis_iff_nbhd.2 fun {U x} hx ↦ ?_
  obtain ⟨_, ⟨W', hW', rfl⟩, hxW', -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (show q x ∈ (⊤ : S.Opens) from trivial)
      (⊤ : S.Opens).isOpen
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ U ⊓ q ⁻¹ᵁ W' from ⟨hx, hxW'⟩)
      (U ⊓ q ⁻¹ᵁ W').isOpen
  exact ⟨W, ⟨hW, W', hW', hWU.trans Set.inter_subset_right⟩, hxW, hWU.trans Set.inter_subset_left⟩

/-- The intersections meet small affine opens in affine opens. -/
theorem HasAffineMeets.isAffineOpen_inf (hV : HasAffineMeets q V) {s : Finset κ} (hs : s.Nonempty)
    {W : Z.Opens} (hW : IsAffineOpen W) {W' : S.Opens} (hW' : IsAffineOpen W')
    (h : W ≤ q ⁻¹ᵁ W') : IsAffineOpen (s.inf V ⊓ W) := by
  have e : s.inf V ⊓ W = (s.inf V ⊓ q ⁻¹ᵁ W') ⊓ W := by
    rw [inf_assoc, inf_eq_right.2 h]
  rw [e]
  exact (hV s hs W' hW').inf hW

/-- The inclusions of the intersections are affine. -/
theorem HasAffineMeets.isAffineHom (hV : HasAffineMeets q V) {s : Finset κ} (hs : s.Nonempty) :
    IsAffineHom (s.inf V).ι := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
  obtain ⟨W, ⟨hW, W', hW', hle⟩, hxW, -⟩ :=
    Opens.isBasis_iff_nbhd.1 (isBasis_affineOpens_over q) (show x ∈ (⊤ : Z.Opens) from trivial)
  refine ⟨W, hxW, hW, ?_⟩
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (s.inf V).ι,
    Scheme.Modules.image_preimage_ι]
  exact hV.isAffineOpen_inf hs hW hW' hle

end Opens

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X}
  {q : Z ⟶ S} {P : Z.left.Modules}

namespace ConnectionAlong

variable (C : ConnectionAlong p q P) {n : ℕ} {κ : Type} [LinearOrder κ] [Fintype κ]
  {V : κ → Z.left.Opens} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

include hF in
/-- `DR(p^* M ⊗ P)` has no positive degrees. -/
theorem isZero_deRhamFunctor_X_of_pos (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {b : ℤ} (hb : 0 < b) : IsZero (((C.deRhamFunctor n).obj M).X b) := by
  obtain ⟨i, hi⟩ : ∃ i, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = b :=
    ⟨(b + n).toNat, by simp only [ComplexShape.embeddingUpIntGE_f]; omega⟩
  exact ((SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map_isZero
    (isZero_relativeForms_of_lt F hF
      (by simp only [ComplexShape.embeddingUpIntGE_f] at hi; omega) _)).of_iso
    ((C.tensor _).deRhamComplexNat.extendXIso _ hi)

include hF in
/-- A degree of the transform only sees the degrees at least that one. -/
theorem isIso_totalDeRham_map_f {K L : CochainComplex (DModule X) ℤ} (φ : K ⟶ L) (m : ℤ)
    (h : ∀ a, m ≤ a → IsIso (φ.f a)) : IsIso (((C.totalDeRham n).map φ).f m) := by
  refine HomologicalComplex₂.isIso_total_map_f (K :=
    (((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n).mapHomologicalComplex _).obj K)
    (L := (((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n).mapHomologicalComplex _).obj L)
    ((((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n).mapHomologicalComplex _).map φ) m
    fun a b hab ↦ ?_
  by_cases hb : 0 < b
  · exact ⟨0, (C.isZero_deRhamFunctor_X_of_pos F hF _ hb).eq_of_src _ _,
      (C.isZero_deRhamFunctor_X_of_pos F hF _ hb).eq_of_src _ _⟩
  · have : IsIso (φ.f a) := h a (by change a + b = m at hab; omega)
    exact inferInstanceAs (IsIso (((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n ⋙
      HomologicalComplex.eval _ _ b).map (φ.f a)))

/-- The transform of a bounded below complex is bounded below. -/
theorem isZero_totalDeRham_X (K : CochainComplex (DModule X) ℤ) (a m : ℤ)
    [K.IsStrictlyGE a] (hm : m < a - n) : IsZero (((C.totalDeRham n).obj K).X m) := by
  refine HomologicalComplex₂.isZero_total_X m fun i j hij ↦ ?_
  change i + j = m at hij
  by_cases hj : ∃ l, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f l = j
  · obtain ⟨l, hl⟩ := hj
    simp only [ComplexShape.embeddingUpIntGE_f] at hl
    have h0 : IsZero (K.X i) := K.isZero_of_isStrictlyGE a i (by omega)
    exact Functor.map_isZero ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n ⋙
      HomologicalComplex.eval _ _ j) h0
  · exact (C.tensor _).deRhamComplexNat.isZero_extend_X _ j fun l hl => hj ⟨l, hl⟩

variable [Z.left.IsSeparated]

include hF in
/-- The terms of the Čech complex of the transform are adapted to sections over opens that meet
the intersections in affine opens. -/
theorem isSectionsAcyclic_totalOn [P.IsQuasicoherent] (hV : HasAffineMeets q.left V)
    [HasExt.{u} (SheafOfModules.{u} (pulledBackSheaf q.left))]
    [EnoughInjectives (SheafOfModules.{u} (pulledBackSheaf q.left))]
    (K : CochainComplex (DModule X) ℤ) {W : Z.left.Opens}
    (hW : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V ⊓ W)) (m : ℤ) :
    IsSectionsAcyclic W (((C.totalDeRham n ⋙
      AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q.left) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily κ)).obj K).X m) := by
  let L := (C.totalDeRham n).obj K
  choose M hM e using fun s : AlternatingCech.nonemptyFamily κ ↦
    C.isRestrictedQuasicoherent_totalDeRham_X F hF K (m + 1 - (s.1.card : ℤ))
  let G := fromModules (pulledBackInclusion q.left)
  have : PreservesFiniteBiproducts G := Functor.preservesFiniteBiproductsOfAdditive G
  let N (s : AlternatingCech.nonemptyFamily κ) : Z.left.Modules :=
    Scheme.Modules.extendOpen (s.1.inf V) (M s)
  refine (isAcyclicClass_sectionsAt W).of_iso ?_
    (isSectionsAcyclic_restrictScalars (pulledBackInclusion q.left)
      (Scheme.Modules.isAcyclicOn_pi (P := N) fun s ↦ ?_))
  · exact PreservesProduct.iso G N ≪≫ HasLimit.isoOfNatIso (Discrete.natIso fun s ↦
      (extendRestrictIso q.left (s.as.1.inf V) (M s.as)).symm ≪≫
        (extendFromOpen (s.as.1.inf V) (pulledBackSheaf q.left)).mapIso (e s.as).some)
  · have hs := AlternatingCech.mem_nonemptyFamily.1 s.2
    have := hV.isAffineHom hs
    have : (M s).IsQuasicoherent := hM s
    refine Scheme.Modules.isAcyclicOn_pushforward_of_isAffineOpen (s.1.inf V).ι _ ?_
    rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (s.1.inf V).ι,
      Scheme.Modules.image_preimage_ι]
    exact hW s.1 hs

include hF in
/-- **The comparison.** The direct image of a quasi-isomorphism from the Čech complex of the
transform to a K-injective complex is a quasi-isomorphism. -/
theorem quasiIso_relativePushforward_map_resolution [P.IsQuasicoherent]
    (hV : HasAffineMeets q.left V) (K : CochainComplex (DModule X) ℤ)
    {R : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ} (η : 𝟭 _ ⟶ R)
    (hR : ∀ L, QuasiIso (η.app L) ∧ (R.obj L).IsKInjective) :
    QuasiIso (((relativePushforward q.left).mapHomologicalComplex (.up ℤ)).map
      (η.app ((C.totalDeRham n ⋙
        AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q.left) V)
          (AlternatingCech.isUpperFamily_nonemptyFamily κ)).obj K))) := by
  have := SheafOfModules.isGrothendieckAbelian (pulledBackSheaf q.left)
  have := IsGrothendieckAbelian.hasExt.{u} (SheafOfModules.{u} (pulledBackSheaf q.left))
  let Φ := C.totalDeRham n ⋙
    AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q.left) V)
      (AlternatingCech.isUpperFamily_nonemptyFamily κ)
  let a (l : ℕ) : ℤ := -(l : ℤ)
  have ha (l : ℕ) : a (l + 1) ≤ a l := by simp only [a]; omega
  let Ω := {W : Z.left.Opens // ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V ⊓ W)}
  have main (W : Ω) : QuasiIso (((sectionsAt W.1).mapHomologicalComplex (.up ℤ)).map
      (η.app (Φ.obj K))) := by
    have := (hR (Φ.obj K)).1
    have := (hR (Φ.obj K)).2
    have (l : ℕ) : (R.obj (Φ.obj (K.truncGE (a l)))).IsKInjective := (hR _).2
    refine CochainComplex.quasiIso_map_of_stabilising
      (π := fun l ↦ Φ.map (K.πTruncGE (a l))) (t := fun l ↦ Φ.map (K.truncGETransition (ha l)))
      (fun W : Ω ↦ sectionsAt W.1) (fun φ hφ ↦ ?_) (fun l ↦ ?_) (fun m ↦ ?_) (η.app (Φ.obj K))
      (fun l ↦ R.map (Φ.map (K.πTruncGE (a l)))) (fun l ↦ η.app _)
      (fun l ↦ R.map (Φ.map (K.truncGETransition (ha l)))) (fun l ↦ ?_) (fun l ↦ ?_) (fun l ↦ ?_)
      (fun W l ↦ ?_) W
    · exact quasiIso_of_sectionsAt (isBasis_affineOpens_over q.left) φ
        fun W ⟨hW, W', hW', hle⟩ ↦ hφ ⟨W, fun s hs ↦ hV.isAffineOpen_inf hs hW hW' hle⟩
    · exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map (K.πTruncGE_truncGETransition (ha l)))
    · refine ⟨((Fintype.card κ : ℤ) - m).toNat, fun l hl ↦ ?_⟩
      have hb : ∀ b, m + 1 - (Fintype.card κ : ℤ) ≤ b → IsIso ((K.πTruncGE (a l)).f b) :=
        fun b hb ↦ K.isIso_πTruncGE_f (by simp only [a]; omega)
      have (s : AlternatingCech.nonemptyFamily κ) :
          IsIso ((extendFromOpen (s.1.inf V) (pulledBackSheaf q.left)).map
            (((C.totalDeRham n).map (K.πTruncGE (a l))).f (m + 1 - (s.1.card : ℤ)))) := by
        have := C.isIso_totalDeRham_map_f F hF (K.πTruncGE (a l)) (m + 1 - (s.1.card : ℤ))
          fun b hb' ↦ hb b (by have := Finset.card_le_univ s.1; omega)
        infer_instance
      exact inferInstanceAs (IsIso (Limits.Pi.map fun s : AlternatingCech.nonemptyFamily κ ↦
        (extendFromOpen (s.1.inf V) (pulledBackSheaf q.left)).map
          (((C.totalDeRham n).map (K.πTruncGE (a l))).f (m + 1 - (s.1.card : ℤ)))))
    · exact (η.naturality _).symm
    · exact η.naturality _
    · rw [← R.map_comp, ← Φ.map_comp, K.πTruncGE_truncGETransition]
    · have := (hR (Φ.obj (K.truncGE (a l)))).1
      have : (Φ.obj (K.truncGE (a l))).IsStrictlyGE (a l - n) := by
        rw [CochainComplex.isStrictlyGE_iff]
        intro m hm
        refine (IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun s ↦ ?_)
        exact (Functor.map_isZero (extendFromOpen (s.1.inf V) (pulledBackSheaf q.left))
          (C.isZero_totalDeRham_X (K.truncGE (a l)) (a l) _ (by
            have := Finset.card_pos.2 (AlternatingCech.mem_nonemptyFamily.1 s.2)
            omega))).eq_of_tgt _ _
      exact (isAcyclicClass_sectionsAt W.1).quasiIso_map_of_isKInjective (a l - n)
        (fun m ↦ C.isSectionsAcyclic_totalOn F hF hV (K.truncGE (a l)) W.2 m)
        (η.app (Φ.obj (K.truncGE (a l))))
  exact quasiIso_of_sectionsAt
    (R := S.left.ringCatSheaf) S.left.isBasis_affineOpens _ fun W hW ↦
      main ⟨q.left ⁻¹ᵁ W, fun s hs ↦ hV s hs W hW⟩

variable (V) in
/-- The resolved transform goes to the resolved Čech complex of the transform. -/
def resolvedToCechResolved
    (R : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ) :
    C.totalDeRham n ⋙ R ⋙ (relativePushforward q.left).mapHomologicalComplex (.up ℤ) ⟶
      C.totalDeRham n ⋙
        AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q.left) V)
          (AlternatingCech.isUpperFamily_nonemptyFamily κ) ⋙
        R ⋙ (relativePushforward q.left).mapHomologicalComplex (.up ℤ) :=
  Functor.whiskerLeft (C.totalDeRham n) (Functor.whiskerRight (extendAugmentation V)
    (R ⋙ (relativePushforward q.left).mapHomologicalComplex (.up ℤ)))

variable (V) in
/-- The transform by Čech complexes goes to the resolved Čech complex of the transform. -/
def cechTransformToResolved
    {R : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ} (η : 𝟭 _ ⟶ R) :
    C.cechTransform n V ⟶ C.totalDeRham n ⋙
      AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q.left) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily κ) ⋙
      R ⋙ (relativePushforward q.left).mapHomologicalComplex (.up ℤ) :=
  Functor.whiskerLeft (C.totalDeRham n) (Functor.whiskerLeft
    (AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q.left) V)
      (AlternatingCech.isUpperFamily_nonemptyFamily κ))
    (Functor.whiskerRight η ((relativePushforward q.left).mapHomologicalComplex (.up ℤ))))

omit [Z.left.IsSeparated] in
/-- The resolved transform is the resolved Čech complex when the opens cover. -/
theorem quasiIso_resolvedToCechResolved (hcov : ⨆ i, V i = ⊤)
    {R : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ} (η : 𝟭 _ ⟶ R)
    (hR : ∀ L, QuasiIso (η.app L) ∧ (R.obj L).IsKInjective)
    (K : CochainComplex (DModule X) ℤ) :
    QuasiIso ((C.resolvedToCechResolved (n := n) V R).app K) := by
  let L := (C.totalDeRham n).obj K
  let ε : L ⟶ (AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q.left) V)
      (AlternatingCech.isUpperFamily_nonemptyFamily κ)).obj L :=
    (extendAugmentation (R := pulledBackSheaf q.left) V).app L
  have : QuasiIso ε := quasiIso_extendAugmentation (R := pulledBackSheaf q.left) hcov L
  have := (hR L).1
  have := (hR ((AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q.left) V)
    (AlternatingCech.isUpperFamily_nonemptyFamily κ)).obj L)).1
  have : QuasiIso (η.app L ≫ R.map ε) := by
    rw [show η.app L ≫ R.map ε = ε ≫ η.app _ from (η.naturality ε).symm]
    exact (quasiIso_iff_comp_left ε _).2 (hR _).1
  have : QuasiIso (R.map ε) := quasiIso_of_comp_left (η.app L) _
  have := (hR L).2
  have := (hR ((AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q.left) V)
    (AlternatingCech.isUpperFamily_nonemptyFamily κ)).obj L)).2
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff (R.map ε)).1 inferInstance
  change QuasiIso (((relativePushforward q.left).mapHomologicalComplex (.up ℤ)).map (R.map ε))
  rw [← he]
  exact ((relativePushforward q.left).mapHomotopyEquiv e).quasiIso_hom

include hF in
/-- **The Čech transform computes the derived transform.** -/
theorem quasiIso_cechTransformToResolved [P.IsQuasicoherent] (hV : HasAffineMeets q.left V)
    {R : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ} (η : 𝟭 _ ⟶ R)
    (hR : ∀ L, QuasiIso (η.app L) ∧ (R.obj L).IsKInjective)
    (K : CochainComplex (DModule X) ℤ) :
    QuasiIso ((C.cechTransformToResolved (n := n) V η).app K) :=
  C.quasiIso_relativePushforward_map_resolution F hF hV K η hR

include hF in
/-- For a cover with affine meets the transform by Čech complexes and the derived transform are
joined by natural quasi-isomorphisms. -/
theorem exists_quasiIso_cechTransformQc [P.IsQuasicoherent] [QuasiCompact q.left]
    [QuasiSeparated q.left] [∀ s : Finset κ, QuasiCompact (s.inf V).ι]
    (hcov : ⨆ i, V i = ⊤) (hV : HasAffineMeets q.left V)
    {R : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ} (η : 𝟭 _ ⟶ R)
    (hR : ∀ L, QuasiIso (η.app L) ∧ (R.obj L).IsKInjective) :
    ∃ (W : CochainComplex (DModule X) ℤ ⥤ CochainComplex S.left.Modules ℤ)
      (a : C.totalDeRham n ⋙ R ⋙
        (relativePushforward q.left).mapHomologicalComplex (ComplexShape.up ℤ) ⟶ W)
      (b : C.cechTransformQc V F hF ⋙
        (Scheme.Modules.qcProp S.left).ι.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ W),
      ∀ K, QuasiIso (a.app K) ∧ QuasiIso (b.app K) :=
  ⟨_, C.resolvedToCechResolved V R, C.cechTransformToResolved V η, fun K ↦
    ⟨C.quasiIso_resolvedToCechResolved hcov η hR K,
      C.quasiIso_cechTransformToResolved F hF hV η hR K⟩⟩

end ConnectionAlong

end ClassicalLanglands
