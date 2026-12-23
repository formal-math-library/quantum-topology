import Canon.AlgebraicGeometry.EllipticCurve.TateModule
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- Level `0` of an l.c.c. `ℤ_ℓ`-sheaf vanishes: it is killed by `ℓ⁰ = 1`. -/
theorem IsLisseEllAdic.level_zero {ℓ : ℕ} {F : ℕᵒᵖ ⥤ S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (hF : IsLisseEllAdic S ℓ F) (U : S.Etaleᵒᵖ) (s : (F.obj (op 0)).obj U) : s = 0 := by
  have h0 := congr_arg (fun φ : F.obj (op 0) ⟶ F.obj (op 0) => φ.app U s) (hF.2.1 0)
  simpa using h0

/-- For `n ≤ m` the transition `F_m → F_n` kills `ℓⁿ F_m`, so it factors through `F_m ⊗ ℤ/ℓⁿ`. -/
theorem IsLisseEllAdic.map_smul_eq_zero {ℓ : ℕ} {F : ℕᵒᵖ ⥤ S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (hF : IsLisseEllAdic S ℓ F) {n m : ℕ} (h : n ≤ m) (U : S.Etaleᵒᵖ) (s : (F.obj (op m)).obj U) :
    (F.map (homOfLE h).op).app U (((ℓ : ℤ) ^ n) • s) = 0 := by
  have h0 := congr_arg (fun φ : F.obj (op n) ⟶ F.obj (op n) =>
    φ.app U ((F.map (homOfLE h).op).app U s)) (hF.2.1 n)
  rw [map_zsmul]
  simpa using h0

/-- If level `1` of an l.c.c. `ℤ_ℓ`-sheaf vanishes, every level does (Nakayama): a section of
`F_m` is locally `ℓ`-divisible `m` times over, hence locally `0`, hence `0`. -/
theorem IsLisseEllAdic.eq_zero_of_level_one {ℓ : ℕ} {F : ℕᵒᵖ ⥤ S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (hF : IsLisseEllAdic S ℓ F) (h1 : ∀ U (s : (F.obj (op 1)).obj U), s = 0) (m : ℕ)
    (U : S.Etaleᵒᵖ) (s : (F.obj (op m)).obj U) : s = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact hF.level_zero U s
  have hsm : ∀ (n : ℤ) {X : AddCommGrpCat.{u}} (x : X), (n • 𝟙 X) x = n • x := fun _ _ _ => rfl
  have hdiv : ∀ (k : ℕ) (V : S.Etaleᵒᵖ) (t : (F.obj (op m)).obj V),
      Presheaf.imageSieve (((ℓ : ℤ) ^ k) • 𝟙 (F.obj (op m))) t ∈
        S.smallEtaleTopology V.unop := by
    intro k
    induction k with
    | zero =>
      intro V t
      refine GrothendieckTopology.superset_covering _ (fun W f _ => ?_)
        (GrothendieckTopology.top_mem _ _)
      exact ⟨(F.obj (op m)).map f.op t, by simp⟩
    | succ k ih =>
      intro V t
      refine GrothendieckTopology.transitive _ (ih V t) _ fun W f ⟨t', ht'⟩ => ?_
      refine GrothendieckTopology.superset_covering _ ?_
        (hF.2.2.2.2 1 m hm (op W) t' (h1 _ _))
      rintro W' g ⟨u', hu'⟩
      refine ⟨u', ?_⟩
      simp only [NatTrans.app_zsmul, NatTrans.id_app, hsm] at ht' hu' ⊢
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← ht', map_zsmul, ← hu',
        pow_one, pow_succ, mul_comm, mul_zsmul]
      exact smul_comm _ _ _
  have hk : ∀ (W : S.Etaleᵒᵖ) (t : (F.obj (op m)).obj W), ((ℓ : ℤ) ^ m) • t = 0 := fun W t => by
    simpa using congr_arg (fun φ : F.obj (op m) ⟶ F.obj (op m) => φ.app W t) (hF.2.1 m)
  let φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ (F.obj (op m)).obj U :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ s).comp AddEquiv.ulift.toAddMonoidHom)
  have hφ : φ = 0 := ((hF.1 m (AddCommGrpCat.of (ULift.{u} ℤ)) _ (hdiv m U s)).isSeparatedFor).ext
    fun W f ⟨t, ht⟩ => by
      change φ ≫ (F.obj (op m)).map f.op = 0 ≫ (F.obj (op m)).map f.op
      ext n
      simp only [NatTrans.app_zsmul, NatTrans.id_app, hsm, hk] at ht
      change (F.obj (op m)).map f.op (n.down • s) = (F.obj (op m)).map f.op 0
      rw [map_zsmul, ← ht, smul_zero, map_zero]
  exact (one_zsmul s).symm.trans (congr_arg (fun ψ => ψ (ULift.up 1)) hφ)

/-- `F ⊗ ℚ_ℓ` inverts multiplication by `ℓ`. -/
theorem LisseEllAdicSheaf.isIso_Q_mul {ℓ : ℕ} (F : LisseEllAdicSheaf S ℓ) :
    IsIso ((LisseEllAdicSheaf.isogenies S ℓ).Q.map
      (ObjectProperty.homMk ((ℓ : ℤ) • 𝟙 F.obj) : F ⟶ F)) := by
  apply MorphismProperty.Q_inverts
  exact show ∃ _ _, _ from ⟨ObjectProperty.homMk (𝟙 F.obj), 1, by simp, by simp⟩

/-- If the zero endomorphism of `F` is an `ℓ`-isogeny, `F` is killed by a power of `ℓ`. -/
theorem LisseEllAdicSheaf.torsion_of_isogenies_zero {ℓ : ℕ} {F : LisseEllAdicSheaf S ℓ}
    (h : LisseEllAdicSheaf.isogenies S ℓ (ObjectProperty.homMk (0 : F.obj ⟶ F.obj) : F ⟶ F)) :
    ∃ k : ℕ, ((ℓ : ℤ) ^ k) • 𝟙 F.obj = 0 := by
  obtain ⟨g, k, h1, -⟩ := h
  exact ⟨k, by rw [← h1]; simp⟩

/-- For `T = ∅` the inverted morphisms are exactly the isomorphisms (`ℤ̂`-sheaves). -/
theorem adelicIsogenies_empty :
    adelicIsogenies S ∅ =
      MorphismProperty.isomorphisms (∀ ℓ : Nat.Primes, LisseEllAdicSheaf S ℓ) := by
  ext F G f
  rw [MorphismProperty.isomorphisms.iff, isIso_pi_iff]
  constructor
  · rintro ⟨-, h, -⟩
    exact fun ℓ => h ℓ (Set.notMem_empty ℓ)
  · intro h
    exact show (∀ ℓ ∈ (∅ : Set Nat.Primes), _) ∧ (∀ ℓ ∉ (∅ : Set Nat.Primes), _) ∧ _ from
      ⟨fun ℓ hℓ => absurd hℓ (Set.notMem_empty ℓ), fun ℓ _ => h ℓ, by simp [h]⟩

/-- Multiplication by `ℓ₀` at the `ℓ₀`-component of a family, the identity elsewhere. -/
def mulAt (F : ∀ ℓ : Nat.Primes, LisseEllAdicSheaf S ℓ) (ℓ₀ : Nat.Primes) : F ⟶ F := fun ℓ =>
  if ℓ = ℓ₀ then ObjectProperty.homMk (((ℓ : ℕ) : ℤ) • 𝟙 (F ℓ).obj) else 𝟙 (F ℓ)

/-- For `ℓ₀ ∈ T`, multiplication by `ℓ₀` at `ℓ₀` is invertible among `A_T`-sheaves. -/
theorem isIso_Q_mulAt {T : Set Nat.Primes} {ℓ₀ : Nat.Primes} (h₀ : ℓ₀ ∈ T)
    (F : ∀ ℓ : Nat.Primes, LisseEllAdicSheaf S ℓ) :
    IsIso ((adelicIsogenies S T).Q.map (mulAt F ℓ₀)) := by
  apply MorphismProperty.Q_inverts
  refine show (∀ ℓ ∈ T, _) ∧ (∀ ℓ ∉ T, _) ∧ _ from ⟨fun ℓ _ => ?_, fun ℓ hℓ => ?_, ?_⟩
  · by_cases hl : ℓ = ℓ₀
    · rw [show mulAt F ℓ₀ ℓ = ObjectProperty.homMk (((ℓ : ℕ) : ℤ) • 𝟙 (F ℓ).obj) from if_pos hl]
      exact show ∃ _ _, _ from ⟨ObjectProperty.homMk (𝟙 _), 1, by simp, by simp⟩
    · rw [show mulAt F ℓ₀ ℓ = 𝟙 (F ℓ) from if_neg hl]
      exact show ∃ _ _, _ from ⟨𝟙 _, 0, by simp, by simp⟩
  · rw [show mulAt F ℓ₀ ℓ = 𝟙 (F ℓ) from if_neg (by rintro rfl; exact hℓ h₀)]
    infer_instance
  · refine (Set.finite_singleton ℓ₀).subset fun ℓ hℓ => ?_
    by_contra hne
    exact hℓ (by rw [show mulAt F ℓ₀ ℓ = 𝟙 (F ℓ) from if_neg hne]; infer_instance)

/-- Level `0` of `T_ℓ(E)` is zero: `E_{ℓ⁰} = E_1` is the trivial group. -/
theorem ellAdicTateModule_level_zero (E : CommGrp (Over S)) (ℓ : ℕ) (U : S.Etaleᵒᵖ)
    (x : ((ellAdicTateModule E ℓ).obj (op 0)).obj U) : x = 0 := by
  have hx : (Additive.toMul x).1 ^ 1 = 1 := (Additive.toMul x).2
  rw [pow_one] at hx
  exact Additive.toMul.injective (Subtype.ext hx)

/-- The transition `E_{ℓⁿ⁺¹} → E_{ℓⁿ}` of `T_ℓ(E)` is `x ↦ ℓx`. -/
theorem ellAdicTateModule_map_succ (E : CommGrp (Over S)) (ℓ n : ℕ) (U : S.Etaleᵒᵖ)
    (x : ((ellAdicTateModule E ℓ).obj (op (n + 1))).obj U) :
    (Additive.toMul (((ellAdicTateModule E ℓ).map (homOfLE (Nat.le_add_right n 1)).op).app U
      x)).1 = (Additive.toMul x).1 ^ ℓ := by
  have hmap : (ellAdicTateModule E ℓ).map (homOfLE (Nat.le_add_right n 1)).op =
      Functor.whiskerLeft (Etale.forget S).op (torsionPresheaf.mulEll E ℓ n) := by
    simp [ellAdicTateModule]; rfl
  rw [hmap]
  rfl

/-- The transition `E_{ℓⁿ⁺ᵏ} → E_{ℓⁿ}` of `T_ℓ(E)` is `x ↦ ℓᵏx`. -/
theorem ellAdicTateModule_map (E : CommGrp (Over S)) (ℓ n k : ℕ) (U : S.Etaleᵒᵖ)
    (x : ((ellAdicTateModule E ℓ).obj (op (n + k))).obj U) :
    (Additive.toMul (((ellAdicTateModule E ℓ).map (homOfLE (Nat.le_add_right n k)).op).app U
      x)).1 = (Additive.toMul x).1 ^ (ℓ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show homOfLE (Nat.le_add_right n (k + 1)) =
        homOfLE (Nat.le_add_right n k) ≫ homOfLE (Nat.le_add_right (n + k) 1) from rfl,
      op_comp, Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply, ih,
      ellAdicTateModule_map_succ, ← pow_mul, ← pow_succ']

/-- The `ℓ`-component of `T(E)` is `T_ℓ(E)`. -/
theorem adelicTateModule_component (E : CommGrp (Over S))
    (h : ∀ ℓ : Nat.Primes, IsLisseEllAdic S ℓ (ellAdicTateModule E ℓ)) (ℓ : Nat.Primes) :
    ((Localization.Construction.objEquiv (adelicIsogenies S ∅)).symm
      (adelicTateModule E h) ℓ).obj = ellAdicTateModule E ℓ := rfl

/-- Every level of `T_ℓ` of the trivial group is the zero group. -/
theorem ellAdicTateModule_trivial_eq (ℓ n : ℕ) (U : S.Etaleᵒᵖ)
    (x y : ((ellAdicTateModule (CommGrp.mk (𝟙_ (Over S))) ℓ).obj (op n)).obj U) : x = y :=
  Additive.toMul.injective (Subtype.ext (toUnit_unique _ _))

/-- `T_ℓ` of the trivial group is lisse for every `ℓ`: each level is the constant one-point sheaf,
represented by `𝟙 S`. -/
theorem isLisseEllAdic_trivial (ℓ : ℕ) :
    IsLisseEllAdic S ℓ (ellAdicTateModule (CommGrp.mk (𝟙_ (Over S))) ℓ) := by
  have hz := ellAdicTateModule_trivial_eq (S := S) ℓ
  have hhom : ∀ n (E : AddCommGrpCat.{u}) V
      (a b : E ⟶ ((ellAdicTateModule (CommGrp.mk (𝟙_ (Over S))) ℓ).obj (op n)).obj V), a = b :=
    fun n E V a b => by ext; exact hz _ _ _ _
  refine ⟨fun n E => fun V R _ x _ => ⟨AddCommGrpCat.ofHom 0, fun W f _ => hhom _ _ _ _ _,
      fun y _ => hhom _ _ _ _ _⟩,
    fun n => ?_, fun n => ⟨Over.mk (𝟙 S), MorphismProperty.id_mem (@IsFinite) _,
      by dsimp; infer_instance, ⟨NatIso.ofComponents (fun V => Equiv.toIso
        { toFun := fun _ => Over.homMk ((Etale.forget S).obj V.unop).hom
          invFun := fun _ => 0
          left_inv := fun _ => hz _ _ _ _
          right_inv := fun x => Over.OverMorphism.ext
            ((Over.w x).symm.trans (Category.comp_id _)) }) ?_⟩⟩,
    fun n m h => Presheaf.isLocallySurjective_of_surjective _ _ fun V x => ⟨0, hz _ _ _ _⟩,
    fun n m h V x _ => GrothendieckTopology.superset_covering _
      (fun W f _ => ⟨0, hz _ _ _ _⟩) (GrothendieckTopology.top_mem _ _)⟩
  · ext; exact hz _ _ _ _
  · intro V W f
    ext
    exact Over.OverMorphism.ext (Over.w ((Etale.forget S).map f.unop)).symm

/-- `T(E)` of the trivial group is a zero object of the `ℤ̂`-sheaves. -/
theorem adelicTateModule_trivial_isZero :
    IsZero (adelicTateModule (CommGrp.mk (𝟙_ (Over S))) fun ℓ => isLisseEllAdic_trivial ℓ) := by
  let X : ∀ ℓ : Nat.Primes, LisseEllAdicSheaf S ℓ := fun ℓ =>
    ⟨ellAdicTateModule (CommGrp.mk (𝟙_ (Over S))) ℓ, isLisseEllAdic_trivial ℓ⟩
  have hl : ∀ ℓ, IsZero (X ℓ) := fun ℓ =>
    IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _
      (Functor.isZero _ fun n => Functor.isZero _ fun V =>
        have : Subsingleton ↑((((S.IsLisseEllAdic ℓ).ι.obj (X ℓ)).obj n).obj V) :=
          ⟨ellAdicTateModule_trivial_eq ℓ n.unop V⟩
        AddCommGrpCat.isZero_of_subsingleton _)
  have hX : IsZero X :=
    ⟨fun Y => ⟨⟨⟨fun ℓ => (hl ℓ).to_ (Y ℓ)⟩, fun f => funext fun ℓ => (hl ℓ).eq_of_src _ _⟩⟩,
      fun Y => ⟨⟨⟨fun ℓ => (hl ℓ).from_ (Y ℓ)⟩, fun f => funext fun ℓ => (hl ℓ).eq_of_tgt _ _⟩⟩⟩
  have : (𝟭 _).IsLocalization (adelicIsogenies S ∅) :=
    Functor.IsLocalization.for_id _ adelicIsogenies_empty.le
  let e := Localization.uniq (adelicIsogenies S ∅).Q (𝟭 _) (adelicIsogenies S ∅)
  exact IsZero.of_full_of_faithful_of_isZero e.functor _
    (hX.of_iso ((Localization.compUniqFunctor (adelicIsogenies S ∅).Q (𝟭 _) _).app X))

/-- `T(E)` and `V_f(E)` have the same underlying family: `V_f(E)` is `T(E) ⊗ ℚ`. -/
theorem rationalTateModule_family (E : CommGrp (Over S))
    (h : ∀ ℓ : Nat.Primes, IsLisseEllAdic S ℓ (ellAdicTateModule E ℓ)) :
    (Localization.Construction.objEquiv (adelicIsogenies S .univ)).symm (rationalTateModule E h) =
      (Localization.Construction.objEquiv (adelicIsogenies S ∅)).symm (adelicTateModule E h) :=
  rfl

/-- In `V_f(E)`, multiplication by any prime `ℓ₀` at the `ℓ₀`-component is invertible. -/
theorem rationalTateModule_isIso_mulAt (E : CommGrp (Over S))
    (h : ∀ ℓ : Nat.Primes, IsLisseEllAdic S ℓ (ellAdicTateModule E ℓ)) (ℓ₀ : Nat.Primes) :
    IsIso ((adelicIsogenies S .univ).Q.map (mulAt (fun ℓ => ⟨ellAdicTateModule E ℓ, h ℓ⟩) ℓ₀) :
      rationalTateModule E h ⟶ rationalTateModule E h) :=
  isIso_Q_mulAt (Set.mem_univ ℓ₀) _

/-- The comparison functor `ℤ̂`-sheaves ⥤ `A_f`-sheaves, `F ↦ F ⊗ ℚ`. -/
def LisseAdelicSheaf.toRational (S : Scheme.{u}) :
    LisseAdelicSheaf S ∅ ⥤ LisseAdelicSheaf S .univ :=
  Localization.Construction.lift (adelicIsogenies S .univ).Q fun _ _ f hf => by
    rw [adelicIsogenies_empty] at hf
    have : IsIso f := hf
    infer_instance

/-- `V_f(E) = T(E) ⊗ ℚ`: `V_f(E)` is the image of `T(E)` under the comparison functor. -/
theorem rationalTateModule_eq_toRational (E : CommGrp (Over S))
    (h : ∀ ℓ : Nat.Primes, IsLisseEllAdic S ℓ (ellAdicTateModule E ℓ)) :
    Nonempty ((LisseAdelicSheaf.toRational S).obj (adelicTateModule E h) ≅
      rationalTateModule E h) :=
  ⟨eqToIso (Functor.congr_obj (Localization.Construction.fac _ _ :
    (adelicIsogenies S ∅).Q ⋙ LisseAdelicSheaf.toRational S = _) _)⟩

/-- Over a field `K`, the trivial group scheme `Spec K` is not an elliptic curve: it is smooth of
relative dimension `0`, not `1`. -/
theorem not_isEllipticCurve_trivial (K : Type u) [Field K] :
    ¬ IsEllipticCurve (Spec (.of K)) (CommGrp.mk (𝟙_ (Over (Spec (.of K))))) := by
  rintro ⟨-, h, -⟩
  have h' : SmoothOfRelativeDimension 1 (Spec.map (𝟙 (CommRingCat.of K))) := by
    rw [Spec.map_id]; exact h
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)] at h'
  obtain ⟨s, hs, H⟩ := h'
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ s, t ≠ 0 := by
    by_contra! hc
    rw [Ideal.span_eq_bot.2 hc] at hs
    exact bot_ne_top hs
  have H1 := H t ht
  simp only [CommRingCat.hom_id, RingHom.comp_id] at H1
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at H1
  have : Nontrivial (Localization.Away t) :=
    (IsLocalization.injective (Localization.Away t)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ht0)).nontrivial
  have hr : Module.rank (Localization.Away t) Ω[Localization.Away t⁄K] = (1 : ℕ) :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1
  rw [rank_subsingleton'] at hr
  simp at hr

/-- Over the empty base `Spec 0`, the trivial group scheme is an elliptic curve. -/
theorem isEllipticCurve_trivial_empty :
    IsEllipticCurve (Spec (.of PUnit.{u + 1}))
      (CommGrp.mk (𝟙_ (Over (Spec (.of PUnit.{u + 1}))))) :=
  ⟨by change IsProper (𝟙 (Spec (CommRingCat.of PUnit.{u + 1}))); infer_instance,
    ⟨fun x => spec_punit_isEmpty.elim x⟩,
    ⟨by
      intro K _ y _ _ _ _
      exact spec_punit_isEmpty.elim (y (show Spec (.of K) from IsLocalRing.closedPoint K))⟩⟩

/-- The identity of an elliptic curve is an isogeny. -/
theorem EllipticCurve.isogenies_id (E : EllipticCurve S) : EllipticCurve.isogenies S (𝟙 E) := by
  show IsFinite (𝟙 _) ∧ Flat (𝟙 _) ∧ Surjective (𝟙 _)
  exact ⟨MorphismProperty.id_mem (@IsFinite : MorphismProperty Scheme.{u}) _, inferInstance,
    inferInstance⟩

/-- Elements of `Lie(E/S)(U)` are points of `E(U[ε])` restricting to the identity at `ε = 0`. -/
theorem relativeLieAlgebra_restrict (E : CommGrp (Over S)) (U : (Over S)ᵒᵖ)
    (x : (relativeLieAlgebra E).obj U) :
    lift (𝟙 U.unop) (toUnit U.unop ≫ dualNumberZero S) ≫ (Additive.toMul x).1 = 1 :=
  (Additive.toMul x).2

/-- The trivial group scheme has zero Lie algebra. -/
theorem relativeLieAlgebra_trivial (U : (Over S)ᵒᵖ)
    (x : (relativeLieAlgebra (CommGrp.mk (𝟙_ (Over S)))).obj U) : x = 0 :=
  Additive.toMul.injective (Subtype.ext (toUnit_unique _ _))

/-- Morphisms to `Spec ℤ[ε]` agree when they pull `ε` back to the same section. -/
theorem dualNumberLine.hom_ext_eps {X : Scheme.{u}}
    (p q : X ⟶ Spec (.of (DualNumber (ULift.{u} ℤ))))
    (h : p.appTop ((ΓSpecIso (.of (DualNumber (ULift.{u} ℤ)))).inv DualNumber.eps) =
      q.appTop ((ΓSpecIso (.of (DualNumber (ULift.{u} ℤ)))).inv DualNumber.eps)) : p = q := by
  refine ext_of_isAffine ((cancel_epi (ΓSpecIso (.of (DualNumber (ULift.{u} ℤ)))).inv).1 ?_)
  ext1
  ext y
  · have hy : y = ((y.down : ℤ) : ULift.{u} ℤ) := by ext; rw [ULift.down_intCast, Int.cast_id]
    rw [RingHom.comp_apply, RingHom.comp_apply, hy]
    simp only [map_intCast]
  · exact h

/-- The morphism `X → Spec ℤ[ε]` of a square-zero section `e` pulls `ε` back to `e`. -/
theorem dualNumberLine.appTop_eval {X : Scheme.{u}} (e : Γ(X, ⊤)) (he : e * e = 0) :
    (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (dualNumberEval e he))).appTop
      ((ΓSpecIso (.of (DualNumber (ULift.{u} ℤ)))).inv DualNumber.eps) = e := by
  simp [dualNumberEval]

/-- The zero section `ε ↦ 0` pulls `ε` back to `0`. -/
theorem dualNumberLine.zero_eps (U : Over S) :
    ((toUnit U).left ≫ (dualNumberZero S).left ≫ prod.snd).appTop
      ((ΓSpecIso (.of (DualNumber (ULift.{u} ℤ)))).inv DualNumber.eps) = 0 := by
  have := congrArg (fun φ => φ.hom DualNumber.eps) (ΓSpecIso_inv_naturality (CommRingCat.ofHom
    (TrivSqZeroExt.fstHom (ULift.{u} ℤ) (ULift.{u} ℤ) (ULift.{u} ℤ)).toRingHom))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
  simp only [dualNumberZero, Over.homMk_left, Category.assoc, prod.lift_snd, Hom.comp_appTop,
    CommRingCat.comp_apply]
  rw [← this]
  simp

/-- `Spec` of a ring map `φ` out of `ℤ[ε]` pulls `ε` back to `φ ε`. -/
theorem dualNumberLine.spec_map_eps {B : CommRingCat.{u}}
    (φ : CommRingCat.of (DualNumber (ULift.{u} ℤ)) ⟶ B) :
    (Spec.map φ).appTop ((ΓSpecIso (.of (DualNumber (ULift.{u} ℤ)))).inv DualNumber.eps) =
      (ΓSpecIso B).inv (φ DualNumber.eps) := by
  exact (congrArg (fun ψ => ψ.hom DualNumber.eps) (ΓSpecIso_inv_naturality φ)).symm

/-- Scaling by `1` is the identity of `U[ε]`. -/
theorem dualNumberLine.scale_one (U : Over S) : dualNumberLine.scale U 1 = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp [dualNumberLine.scale]) ?_
  simp only [dualNumberLine.scale, lift_snd, Category.id_comp]
  ext1
  refine prod.hom_ext ((Over.w _).trans (Over.w _).symm) ?_
  simp only [Over.homMk_left, prod.lift_snd]
  apply dualNumberLine.hom_ext_eps
  rw [dualNumberLine.appTop_eval, map_one, _root_.one_mul]

/-- Scaling by `0` factors through the zero section: `U[ε] → U → U[ε]`. -/
theorem dualNumberLine.scale_zero (U : Over S) :
    dualNumberLine.scale U 0 = fst U _ ≫ lift (𝟙 U) (toUnit U ≫ dualNumberZero S) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp [dualNumberLine.scale]) ?_
  simp only [dualNumberLine.scale, lift_snd, Category.assoc]
  ext1
  refine prod.hom_ext ((Over.w _).trans (Over.w _).symm) ?_
  simp only [Over.homMk_left, prod.lift_snd, Over.comp_left, Category.assoc]
  apply dualNumberLine.hom_ext_eps
  rw [dualNumberLine.appTop_eval, map_zero, zero_mul, Hom.comp_appTop, CommRingCat.comp_apply,
    dualNumberLine.zero_eps, map_zero]

/-- The `𝒪`-action on `Lie(E/S)`: `1` acts as the identity. -/
theorem relativeLieAlgebra_one_smul (E : CommGrp (Over S)) (U : (Over S)ᵒᵖ)
    (x : (relativeLieAlgebra E).obj U) : (1 : Γ(U.unop.left, ⊤)) • x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change dualNumberLine.scale U.unop 1 ≫ (Additive.toMul x).1 = (Additive.toMul x).1
  rw [dualNumberLine.scale_one, Category.id_comp]

/-- The `𝒪`-action on `Lie(E/S)`: `0` acts as zero (`ε ↦ 0` lands on the zero section). -/
theorem relativeLieAlgebra_zero_smul (E : CommGrp (Over S)) (U : (Over S)ᵒᵖ)
    (x : (relativeLieAlgebra E).obj U) : (0 : Γ(U.unop.left, ⊤)) • x = 0 := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change dualNumberLine.scale U.unop 0 ≫ (Additive.toMul x).1 = 1
  rw [dualNumberLine.scale_zero, Category.assoc, show lift (𝟙 U.unop)
    (toUnit U.unop ≫ dualNumberZero S) ≫ (Additive.toMul x).1 = 1 from (Additive.toMul x).2,
    MonObj.comp_one]

/-- Over a nonempty base the zero section `S → S[ε]` is not an isomorphism: `S[ε]` is a genuine
first-order thickening. -/
theorem not_isIso_dualNumberZero (S : Scheme.{u}) [Nonempty S] : ¬ IsIso (dualNumberZero S) := by
  intro hiso
  obtain ⟨s⟩ := ‹Nonempty S›
  let κ := S.residueField s
  let t : Spec (.of (DualNumber κ)) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap κ (DualNumber κ))) ≫ S.fromSpecResidueField s
  let q : Spec (.of (DualNumber κ)) ⟶ Spec (.of (DualNumber (ULift.{u} ℤ))) :=
    Spec.map (CommRingCat.ofHom (dualNumberEval (B := DualNumber κ) DualNumber.eps
      DualNumber.eps_mul_eps))
  have h1 : (dualNumberZero S).left ≫ prod.fst = 𝟙 S := prod.lift_fst _ _
  have : IsIso (dualNumberZero S).left := (Over.forget S).map_isIso (dualNumberZero S)
  have h2 : prod.fst ≫ (dualNumberZero S).left = 𝟙 _ := by
    erw [← IsIso.inv_eq_of_hom_inv_id h1]
    exact IsIso.inv_hom_id _
  have h3 : prod.lift t q ≫ prod.snd =
      prod.lift t q ≫ prod.fst ≫ (dualNumberZero S).left ≫ prod.snd := by
    erw [reassoc_of% h2]
  simp only [prod.lift_snd, prod.lift_fst_assoc, dualNumberZero, Over.homMk_left] at h3
  have h4 := congrArg (fun p => p.appTop
    ((ΓSpecIso (.of (DualNumber (ULift.{u} ℤ)))).inv DualNumber.eps)) h3
  simp only [q, Hom.comp_appTop, CommRingCat.comp_apply] at h4
  rw [dualNumberLine.spec_map_eps, dualNumberLine.spec_map_eps] at h4
  simp only [dualNumberEval, CommRingCat.hom_ofHom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, DualNumber.fst_eps, DualNumber.snd_eps, ULift.zero_down, ULift.one_down,
    Int.cast_zero, Int.cast_one, zero_add, _root_.one_mul, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, TrivSqZeroExt.fstHom_apply, map_zero] at h4
  have h5 := congrArg (fun y => ((ΓSpecIso (.of (DualNumber κ))).hom y).snd) h4
  simp at h5

end AlgebraicGeometry.Scheme
