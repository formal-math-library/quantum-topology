import Canon.AlgebraicGeometry.Perverse.Perversity
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Analysis.Complex.Basic

universe w u

open CategoryTheory Limits Set

namespace Stratification

/-- Dualizing twice returns the perversity. -/
theorem dualPerversity_dualPerversity {ι : Type} (dim : ι → ℕ) (p : ι → ℤ) :
    dualPerversity dim (dualPerversity dim p) = p := by
  funext S; simp only [dualPerversity]; ring

/-- The middle perversity is self-dual. -/
theorem dualPerversity_middlePerversity {ι : Type} (dim : ι → ℕ) (h : ∀ S, Even (dim S)) :
    dualPerversity dim (middlePerversity dim h) = middlePerversity dim h := by
  funext S; obtain ⟨r, hr⟩ := h S; simp only [dualPerversity, middlePerversity]; omega

/-- The dual of the zero perversity on a stratum of dimension `2` is `-2`. -/
theorem dualPerversity_zero_two : dualPerversity (fun _ : Unit => 2) (fun _ => 0) () = -2 := by
  norm_num [dualPerversity]

/-- On a point (dimension `0`) the middle perversity is `0`. -/
theorem middlePerversity_point :
    middlePerversity (fun _ : Unit => 0) (fun _ => ⟨0, rfl⟩) () = 0 := by
  norm_num [middlePerversity]

/-- On a stratum of real dimension `4` the middle perversity is `-2`. -/
theorem middlePerversity_four :
    middlePerversity (fun _ : Unit => 4) (fun _ => ⟨2, rfl⟩) () = -2 := by
  norm_num [middlePerversity]

/-- In the Sierpiński space the point `False` is closed. -/
theorem sierpinski_isClosed_false : IsClosed ({False} : Set Prop) := by
  have : ({False} : Set Prop) = {True}ᶜ := by
    ext x
    simp only [Set.mem_singleton_iff, eq_iff_iff, iff_false, «Prop».compl_singleton,
      not_true_eq_false]
  rw [this]; exact isOpen_singleton_true.isClosed_compl

/-- The Sierpiński space stratified by its two points: `{True}` open, `{False}` closed. -/
def sierpinskiStratification : Stratification Prop Prop where
  strat := id
  surjective_strat := Function.surjective_id
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed α := by
    rcases Classical.propComplete α with rfl | rfl
    · exact isOpen_singleton_true.isLocallyClosed
    · exact sierpinski_isClosed_false.isLocallyClosed
  frontier_axiom α := ⟨closure (id ⁻¹' {α}), rfl⟩

open Classical in
/-- `p(True) = 0`, `p(False) = 1` is monotone on the Sierpiński space. -/
theorem isMonotonePerversity_sierpinski :
    sierpinskiStratification.IsMonotonePerversity (fun α : Prop => if α then (0 : ℤ) else 1) := by
  intro α β h
  have hα : α ∈ closure ({β} : Set Prop) := h (Set.mem_singleton α)
  rcases Classical.propComplete β with rfl | rfl
  · rcases Classical.propComplete α with rfl | rfl <;>
      simp only [if_true, if_false, le_refl, zero_le_one]
  · rw [sierpinski_isClosed_false.closure_eq, Set.mem_singleton_iff] at hα
    subst hα; exact le_rfl

open Classical in
/-- `p(True) = 0`, `p(False) = -1` is not monotone: `{False}` lies in the closure of `{True}`. -/
theorem not_isMonotonePerversity_sierpinski :
    ¬ sierpinskiStratification.IsMonotonePerversity
      (fun α : Prop => if α then (0 : ℤ) else -1) := by
  intro h
  have := h False True (fun x hx => by
    have hx' : x = False := hx
    subst hx'
    rw [mem_closure_iff_nhds, nhds_false]
    intro t ht
    rw [Filter.mem_top] at ht
    subst ht
    exact ⟨True, trivial, rfl⟩)
  simp only [if_true, if_false, Int.reduceLE] at this

namespace DimensionPerversity

/-- The middle dimension perversity `p(n) = -n/2` (BBD §2.2.1, the autodual perversity
`p^{1/2}`). -/
def middleDim : DimensionPerversity where
  toFun n := -((n.1 : ℤ) / 2)
  le_sub n m h := by
    obtain ⟨a, ha⟩ := n.2; obtain ⟨b, hb⟩ := m.2; constructor <;> omega

/-- The top dimension perversity `p(n) = 0`. -/
def topDim : DimensionPerversity where
  toFun _ := 0
  le_sub n m h := by constructor <;> omega

/-- The middle dimension perversity is self-dual. -/
theorem middleDim_dual (n : {n : ℕ // Even n}) : middleDim.dual.toFun n = middleDim.toFun n := by
  obtain ⟨a, ha⟩ := n.2; simp only [dual, middleDim]; omega

/-- The dual of the zero dimension perversity at `n = 2` is `-2`. -/
theorem topDim_dual_two : topDim.dual.toFun ⟨2, even_two⟩ = -2 := by
  norm_num [dual, topDim]

/-- `p(n) = -2n` is not a dimension perversity: `p*` would increase. -/
theorem not_exists_neg_two_mul :
    ¬ ∃ P : DimensionPerversity, ∀ n, P.toFun n = -2 * (n.1 : ℤ) := by
  rintro ⟨P, hP⟩
  have := (P.le_sub ⟨0, ⟨0, rfl⟩⟩ ⟨2, even_two⟩ (by decide)).2
  rw [hP, hP] at this
  norm_num at this

/-- The induced perversity of the middle dimension perversity is the middle perversity of the
real dimensions `2 dim_alg`. -/
theorem middleDim_toPerversity {ι : Type} (dimAlg : ι → ℕ) :
    middleDim.toPerversity dimAlg =
      middlePerversity (fun S => 2 * dimAlg S) (fun _ => even_two_mul _) := rfl

end DimensionPerversity

end Stratification

/-- `[-∞, +∞]` has no integer lower bound other than `-∞`. -/
theorem EInt.eq_bot_of_forall_le (x : EInt) (h : ∀ n : ℤ, x ≤ n) : x = ⊥ := by
  induction x using WithBotTop.rec with
  | bot => rfl
  | coe m => have := h (m - 1); rw [WithBotTop.coe_le_coe] at this; omega
  | top => have := h 0; simp only [top_le_iff, WithBotTop.coe_ne_top] at this

namespace TopCat

variable {X : TopCat.{u}} {R : Type u}

/-- The restriction of a zero sheaf is zero. -/
theorem Sheaf.isZero_restrictSubset [Ring R] {G : X.Sheaf (ModuleCat.{u} R)} (hG : IsZero G)
    (S : Set X) : IsZero (G.restrictSubset S) :=
  Functor.map_isZero _ hG

/-- The stalks of a zero sheaf are zero. -/
theorem Sheaf.subsingleton_stalk [Ring R] {G : X.Sheaf (ModuleCat.{u} R)} (hG : IsZero G)
    (x : X) : Subsingleton (G.presheaf.stalk x) :=
  ModuleCat.subsingleton_of_isZero
    ((Sheaf.forget (ModuleCat.{u} R) X ⋙ Presheaf.stalkFunctor (ModuleCat.{u} R) x).map_isZero hG)

/-- `n₊D^{≤k} ∩ n₊D^{≥k+1} = 0`: the stalks of `H^{k+1}` are both torsion and torsion-free. -/
theorem Sheaf.isZero_of_torsionPlusLE_of_torsionPlusGE [CommRing R]
    [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))] {k : ℤ}
    {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))} (hle : Sheaf.torsionPlusLE R k K)
    (hge : Sheaf.torsionPlusGE R (k + 1) K) : IsZero K := by
  have hH : IsZero ((DerivedCategory.homologyFunctor _ (k + 1)).obj K) := by
    refine (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 fun y => ?_
    have : Subsingleton (((DerivedCategory.homologyFunctor _ (k + 1)).obj K).presheaf.stalk y) :=
      ⟨fun x x' => by
        have key : ∀ z : ((DerivedCategory.homologyFunctor _ (k + 1)).obj K).presheaf.stalk y,
            z = 0 := fun z => by
          obtain ⟨a, ha⟩ := hle.2 y (x := z)
          have := (hge.2 y).isSMulRegular (isRegular_iff_mem_nonZeroDivisors.2 a.2)
          exact this (by simpa only [Submonoid.smul_def, smul_zero] using ha)
        rw [key x, key x']⟩
    exact @ModuleCat.isZero_of_subsingleton _ _ _ this
  have : DerivedCategory.TStructure.t.IsLE K k := by
    refine (DerivedCategory.isLE_iff K k).2 fun i hi => ?_
    rcases eq_or_lt_of_le (show k + 1 ≤ i by omega) with rfl | hi'
    · exact hH
    · exact (DerivedCategory.isLE_iff K (k + 1)).1 ⟨hle.1⟩ i hi'
  have : DerivedCategory.TStructure.t.IsGE K (k + 1) := ⟨hge.1⟩
  exact DerivedCategory.TStructure.t.isZero K k (k + 1)

namespace Stratification.StrataFunctors

variable {𝒮 : X.Stratification}

section Ring

variable [Ring R] [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [∀ i, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum i)).Sheaf (ModuleCat.{u} R))]
  (F : 𝒮.StrataFunctors R)

/-- As in BBD, for the constant perversity `a`, `ᵖD^{≤0}` is the natural `D^{≤a}` (given that
the strata detect zero sheaves, true stalkwise). -/
theorem perverseLE_const_iff
    (hdet : ∀ G : X.Sheaf (ModuleCat.{u} R), (∀ i, IsZero (G.restrictSubset (𝒮.stratum i))) →
      IsZero G) (a : ℤ) (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    F.perverseLE (fun _ => a) K ↔ DerivedCategory.TStructure.t.le a K := by
  constructor
  · intro h
    refine ((DerivedCategory.isLE_iff K a).2 fun n hn => hdet _ fun i => ?_).le
    exact ((DerivedCategory.isLE_iff _ a).1 ⟨h i⟩ n hn).of_iso (F.homologyIso i n K).symm
  · intro h i
    refine ((DerivedCategory.isLE_iff _ a).2 fun n hn => ?_).le
    exact (Sheaf.isZero_restrictSubset ((DerivedCategory.isLE_iff K a).1 ⟨h⟩ n hn) _).of_iso
      (F.homologyIso i n K)

/-- `Hom(i_{S!}G, K) = 0` for `K ∈ ᵖD^{≥0}` and `G ∈ D^{≤p(S)-1}(S)`. -/
theorem perverseGE_hom_eq_zero (p : 𝒮.ι → ℤ) {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))}
    (hK : F.perverseGE p K) (i : 𝒮.ι)
    {G : DerivedCategory ((TopCat.of (𝒮.stratum i)).Sheaf (ModuleCat.{u} R))}
    (hG : DerivedCategory.TStructure.t.le (p i - 1) G) (f : (F.iLowerShriek i).obj G ⟶ K) :
    f = 0 := by
  have : (F.iLowerShriek i).IsLeftAdjoint := ⟨_, ⟨F.adjShriek i⟩⟩
  have h0 : (F.adjShriek i).homEquiv G K f = 0 := by
    have : DerivedCategory.TStructure.t.IsLE G (p i - 1) := ⟨hG⟩
    have : DerivedCategory.TStructure.t.IsGE ((F.iUpperShriek i).obj K) (p i) := ⟨hK.2 i⟩
    exact DerivedCategory.TStructure.t.zero _ (p i - 1) (p i) (by omega)
  rw [← ((F.adjShriek i).homEquiv G K).symm_apply_apply f, h0, Adjunction.homEquiv_counit,
    Functor.map_zero, zero_comp]

/-- `ᵖD^{≤0}` grows with the perversity: `p ≤ q` gives `ᵖD^{≤0} ⊆ ^qD^{≤0}`. -/
theorem perverseLE_mono {p q : 𝒮.ι → ℤ} (hpq : ∀ i, p i ≤ q i)
    {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))} (h : F.perverseLE p K) :
    F.perverseLE q K := fun i =>
  DerivedCategory.TStructure.t.le_monotone (hpq i) _ (h i)

/-- The `≥` half, for a one-stratum stratification: for the constant perversity `a`,
`ᵖD^{≥0}` is the natural `D^{≥a}` (given that the stratum detects zero sheaves). -/
theorem perverseGE_const_iff [Unique 𝒮.ι]
    (hdet : ∀ G : X.Sheaf (ModuleCat.{u} R), (∀ i, IsZero (G.restrictSubset (𝒮.stratum i))) →
      IsZero G) (a : ℤ) (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    F.perverseGE (fun _ => a) K ↔ DerivedCategory.TStructure.t.ge a K := by
  constructor
  · intro hK
    refine ((DerivedCategory.TStructure.t.isGE_iff_orthogonal (a - 1) a (by omega) K).2
      fun Y f hY => ?_).ge
    obtain ⟨G, ⟨e⟩⟩ := F.exists_iLowerShriek_iso default Y
      fun j hj => absurd (Subsingleton.elim j default) hj
    have : DerivedCategory.TStructure.t.IsLE ((F.iUpperStar default).obj Y) (a - 1) :=
      ⟨(F.perverseLE_const_iff hdet (a - 1) Y).2 hY.le default⟩
    have hG : DerivedCategory.TStructure.t.le (a - 1) G :=
      (DerivedCategory.TStructure.t.isLE_of_iso
        ((F.iUpperStar default).mapIso e.symm ≪≫ (F.iLowerShriekCompIso default).app G)
        (a - 1)).le
    have h0 := F.perverseGE_hom_eq_zero (fun _ => a) hK default hG (e.hom ≫ f)
    simpa only [Iso.inv_hom_id_assoc, comp_zero] using congrArg (e.inv ≫ ·) h0
  · intro hK
    refine ⟨⟨a, hK⟩, fun i => ?_⟩
    have : (F.iUpperShriek i).IsRightAdjoint := ⟨_, ⟨F.adjShriek i⟩⟩
    refine ((DerivedCategory.TStructure.t.isGE_iff_orthogonal (a - 1) a (by omega) _).2
      fun L g hL => ?_).ge
    have : DerivedCategory.TStructure.t.IsLE ((F.iLowerShriek i).obj L) (a - 1) := by
      refine ⟨(F.perverseLE_const_iff hdet (a - 1) _).1 fun j => ?_⟩
      obtain rfl := Subsingleton.elim j i
      have : DerivedCategory.TStructure.t.IsLE ((𝟭 _).obj L) (a - 1) := hL
      exact (DerivedCategory.TStructure.t.isLE_of_iso
        ((F.iLowerShriekCompIso j).app L).symm (a - 1)).le
    have : DerivedCategory.TStructure.t.IsGE K a := ⟨hK⟩
    have h0 : ((F.adjShriek i).homEquiv L K).symm g = 0 :=
      DerivedCategory.TStructure.t.zero _ (a - 1) a (by omega)
    rw [← ((F.adjShriek i).homEquiv L K).apply_symm_apply g, h0, Adjunction.homEquiv_unit,
      Functor.map_zero, comp_zero]

/-- The co-support condition is `Hⁿ(i_S^!K) = 0` for `n < -dim_ℂ S`. -/
theorem isCoSupport_iff (dimC : 𝒮.ι → ℕ) (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    F.IsCoSupport dimC K ↔ F.perverseGE (fun i => -(dimC i : ℤ)) K := by
  have : _root_.Stratification.middlePerversity (fun i => 2 * dimC i)
      (fun _ => even_two_mul _) = fun i => -(dimC i : ℤ) := by
    funext i; simp only [_root_.Stratification.middlePerversity]; omega
  simp only [IsCoSupport, this]

/-- `Hom(i_{S!}G, K) = 0` for `K` satisfying the co-support condition and
`G ∈ D^{< -dim_ℂ S}(S)`. -/
theorem isCoSupport_hom_eq_zero (dimC : 𝒮.ι → ℕ) {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))}
    (hK : F.IsCoSupport dimC K) (i : 𝒮.ι)
    {G : DerivedCategory ((TopCat.of (𝒮.stratum i)).Sheaf (ModuleCat.{u} R))}
    (hG : DerivedCategory.TStructure.t.le (-(dimC i : ℤ) - 1) G)
    (f : (F.iLowerShriek i).obj G ⟶ K) : f = 0 :=
  F.perverseGE_hom_eq_zero _ ((F.isCoSupport_iff dimC K).1 hK) i hG f

open ZeroObject in
/-- The zero complex satisfies the co-support condition. -/
theorem isCoSupport_zero (dimC : 𝒮.ι → ℕ) : F.IsCoSupport dimC 0 := by
  refine (F.isCoSupport_iff dimC 0).2
    ⟨⟨0, (DerivedCategory.TStructure.t.isGE_of_isZero (isZero_zero _) 0).ge⟩, fun i => ?_⟩
  have : (F.iUpperShriek i).IsRightAdjoint := ⟨_, ⟨F.adjShriek i⟩⟩
  exact (DerivedCategory.TStructure.t.isGE_of_isZero
    (Functor.map_isZero _ (isZero_zero _)) _).ge

/-- The co-support condition for `dimC` implies it for `dimC + 1`: the bound `n < -dim_ℂ S` on
the vanishing of `Hⁿ(i_S^!K)` only moves down. -/
theorem isCoSupport_add_one (dimC : 𝒮.ι → ℕ) {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))}
    (h : F.IsCoSupport dimC K) : F.IsCoSupport (fun i => dimC i + 1) K := by
  rw [isCoSupport_iff] at h ⊢
  exact ⟨h.1, fun i => DerivedCategory.TStructure.t.ge_antitone
    (by push_cast; omega : -((dimC i + 1 : ℕ) : ℤ) ≤ -(dimC i : ℤ)) _ (h.2 i)⟩

/-- `d(K) ≤ n` whenever `K ∈ ᵖD^{≤n}`. -/
theorem artinInvariant_le (p : 𝒮.ι → ℤ) (n : ℤ) {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))}
    (h : F.perverseLE (fun i => p i + n) K) : F.artinInvariant p K ≤ n :=
  iInf₂_le n h

/-- `d(K) = -∞` when every cohomology sheaf of `K` vanishes (e.g. `K = 0`). -/
theorem artinInvariant_eq_bot (p : 𝒮.ι → ℤ) {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))}
    (hK : ∀ n, IsZero ((DerivedCategory.homologyFunctor _ n).obj K)) :
    F.artinInvariant p K = ⊥ :=
  EInt.eq_bot_of_forall_le _ fun n => F.artinInvariant_le p n fun i =>
    ((DerivedCategory.isLE_iff _ _).2 fun m _ =>
      (Sheaf.isZero_restrictSubset (hK m) _).of_iso (F.homologyIso i m K)).le

/-- `d(K) ≤ n` iff `K ∈ ᵖD^{≤n} = ^{p+n}D^{≤0}`: the infimum is attained. -/
theorem artinInvariant_le_iff (p : 𝒮.ι → ℤ) (n : ℤ)
    {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))} :
    F.artinInvariant p K ≤ n ↔ F.perverseLE (fun i => p i + n) K := by
  refine ⟨fun h => ?_, F.artinInvariant_le p n⟩
  by_contra hn
  have h1 : ((n + 1 : ℤ) : EInt) ≤ F.artinInvariant p K :=
    le_iInf₂ fun m hm => by
      rw [WithBotTop.coe_le_coe]
      by_contra hmn
      exact hn (F.perverseLE_mono (fun i => by omega) hm)
  have h2 := h1.trans h
  rw [WithBotTop.coe_le_coe] at h2
  omega

end Ring

section CommRing

variable [CommRing R] [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [∀ i, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum i)).Sheaf (ModuleCat.{u} R))]
  (F : 𝒮.StrataFunctors R) (p : 𝒮.ι → ℤ) {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))}

/-- `ᵖD^{≤0} ⊆ ᵖ⁺D^{≤0}` (BBD: `n ≤ n₊`). -/
theorem perverseLEPlus_of_perverseLE (h : F.perverseLE p K) : F.perverseLEPlus p K := fun i => by
  refine ⟨DerivedCategory.TStructure.t.le_monotone (by omega : p i ≤ p i + 1) _ (h i),
    fun y => ?_⟩
  have := Sheaf.subsingleton_stalk
    ((DerivedCategory.isLE_iff _ (p i)).1 ⟨h i⟩ (p i + 1) (by omega)) y
  intro x; exact ⟨1, Subsingleton.elim _ _⟩

/-- `ᵖ⁺D^{≤0} ⊆ ᵖ⁺¹D^{≤0}` (BBD: `n₊ ≤ n[-1]`). -/
theorem perverseLE_add_one_of_perverseLEPlus (h : F.perverseLEPlus p K) :
    F.perverseLE (fun i => p i + 1) K := fun i => (h i).1

/-- `ᵖ⁺D^{≥0} ⊆ ᵖD^{≥0}`. -/
theorem perverseGE_of_perverseGEPlus (h : F.perverseGEPlus p K) : F.perverseGE p K :=
  ⟨h.1, fun i => (h.2 i).1⟩

/-- `ᵖ⁺¹D^{≥0} ⊆ ᵖ⁺D^{≥0}`. -/
theorem perverseGEPlus_of_perverseGE_add_one (h : F.perverseGE (fun i => p i + 1) K) :
    F.perverseGEPlus p K := by
  refine ⟨h.1, fun i => ⟨DerivedCategory.TStructure.t.ge_antitone
    (by omega : p i ≤ p i + 1) _ (h.2 i), fun y => ?_⟩⟩
  have := Sheaf.subsingleton_stalk
    ((DerivedCategory.isGE_iff _ (p i + 1)).1 ⟨h.2 i⟩ (p i) (by omega)) y
  exact ⟨by intro r _ a b _; exact Subsingleton.elim a b⟩

end CommRing

end Stratification.StrataFunctors

end TopCat

namespace TopCat.Stratification

noncomputable section

section Derived

variable {C₁ C₂ : Type*} [Category C₁] [Abelian C₁] [Category C₂] [Abelian C₂]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂]

/-- `Hⁿ(F K) ≅ F(Hⁿ K)` for the derived functor of an exact functor `F`. -/
def mapDerivedHomologyIso (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (n : ℤ) (K : DerivedCategory C₁) :
    (DerivedCategory.homologyFunctor C₂ n).obj (F.mapDerivedCategory.obj K) ≅
      F.obj ((DerivedCategory.homologyFunctor C₁ n).obj K) :=
  let L := DerivedCategory.Q.objPreimage K
  let e : DerivedCategory.Q.obj L ≅ K := DerivedCategory.Q.objObjPreimageIso K
  (DerivedCategory.homologyFunctor C₂ n).mapIso (F.mapDerivedCategory.mapIso e.symm) ≪≫
    (DerivedCategory.homologyFunctor C₂ n).mapIso (F.mapDerivedCategoryFactors.app L) ≪≫
    (DerivedCategory.homologyFunctorFactors C₂ n).app _ ≪≫
    (L.sc n).mapHomologyIso F ≪≫
    F.mapIso (((DerivedCategory.homologyFunctorFactors C₁ n).app L).symm ≪≫
      (DerivedCategory.homologyFunctor C₁ n).mapIso e)

/-- `F ⋙ G ≅ 𝟭` for exact `F`, `G` gives `F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ 𝟭`. -/
def mapDerivedCategoryCompIso (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (G : C₂ ⥤ C₁) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (e : F ⋙ G ≅ 𝟭 C₁) :
    F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ 𝟭 _ :=
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ _)
      (F.mapHomologicalComplex _ ⋙ G.mapHomologicalComplex _ ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C₁ _)
    (F.mapHomologicalComplex _ ⋙ G.mapHomologicalComplex _ ⋙ DerivedCategory.Q)
    DerivedCategory.Q _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso e _ ≪≫
        Functor.mapHomologicalComplexIdIso _ _) _ ≪≫
      DerivedCategory.Q.leftUnitor)

/-- The derived equivalence of an exact equivalence. -/
def derivedEquivalence (E : C₁ ≌ C₂) [E.functor.Additive] [E.inverse.Additive] :
    DerivedCategory C₁ ≌ DerivedCategory C₂ :=
  CategoryTheory.Equivalence.mk E.functor.mapDerivedCategory E.inverse.mapDerivedCategory
    (mapDerivedCategoryCompIso _ _ E.unitIso.symm).symm
    (mapDerivedCategoryCompIso _ _ E.counitIso)

end Derived

section Sheaf

variable {A : Type*} [Category A]

/-- A homeomorphism `H : Y ≅ X` gives an equivalence of sheaf categories by pushforward. -/
def sheafPushforwardEquiv {X Y : TopCat.{u}} (H : Y ≅ X) : Y.Sheaf A ≌ X.Sheaf A :=
  CategoryTheory.Equivalence.mk (TopCat.Sheaf.pushforward A H.hom)
    (TopCat.Sheaf.pushforward A H.inv)
    ((Functor.sheafPushforwardContinuousComp' (F := TopologicalSpace.Opens.map H.inv)
        (G := TopologicalSpace.Opens.map H.hom) (TopologicalSpace.Opens.mapMapIso H).counitIso
        A _ _ _ ≪≫ Functor.sheafPushforwardContinuousId _ _).symm)
    (Functor.sheafPushforwardContinuousComp' (F := TopologicalSpace.Opens.map H.hom)
        (G := TopologicalSpace.Opens.map H.inv) (TopologicalSpace.Opens.mapMapIso H).unitIso.symm
        A _ _ _ ≪≫ Functor.sheafPushforwardContinuousId _ _)

/-- The subspace `univ ⊆ X` is homeomorphic to `X` by the inclusion. -/
def univIso (X : TopCat.{u}) : TopCat.of (univ : Set X) ≅ X where
  hom := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  inv := TopCat.ofHom ⟨fun x => ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩

variable (X : TopCat.{u}) (R : Type u) [Ring R]

/-- The restriction `F ↦ F|_X` to `univ ⊆ X` is isomorphic to the inverse of the pushforward
equivalence along the inclusion. -/
def restrictUnivIso :
    TopCat.Sheaf.pullback (ModuleCat.{u} R) (univIso X).hom ≅
      (sheafPushforwardEquiv (A := ModuleCat.{u} R) (univIso X)).inverse :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction _ _).leftAdjointUniq
    (sheafPushforwardEquiv (univIso X)).symm.toAdjunction

instance : (TopCat.Sheaf.pullback (ModuleCat.{u} R) (univIso X).hom).IsEquivalence :=
  Functor.isEquivalence_of_iso (restrictUnivIso X R).symm

instance : (TopCat.Sheaf.pullback (ModuleCat.{u} R) (univIso X).hom).Additive :=
  Functor.additive_of_preserves_binary_products _

end Sheaf

/-- The trivial stratification of `X`: one stratum, `X` itself. -/
def oneStratum (X : TopCat.{u}) : X.Stratification where
  ι := PUnit
  stratum _ := univ
  isLocallyClosed _ := isOpen_univ.isLocallyClosed
  pairwise_disjoint i j h := absurd (Subsingleton.elim i j) h
  iUnion_eq := iUnion_const _
  locallyFinite := locallyFinite_of_finite _

section OneStratum

variable (X : TopCat.{u}) (R : Type u) [Ring R]
  [HasDerivedCategory (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory ((TopCat.of (univ : Set X)).Sheaf (ModuleCat.{u} R))]

/-- The derived restriction `D(X) ≌ D(univ)` of the trivial stratum: the derived functor of the
exact equivalence `F ↦ F|_X`, with inverse the derived `i_* = i_!`. -/
def derivedRestrictUniv :
    DerivedCategory (X.Sheaf (ModuleCat.{u} R)) ≌
      DerivedCategory ((TopCat.of (univ : Set X)).Sheaf (ModuleCat.{u} R)) :=
  let E := (TopCat.Sheaf.pullback (ModuleCat.{u} R) (univIso X).hom).asEquivalence
  haveI : E.functor.Additive :=
    inferInstanceAs (TopCat.Sheaf.pullback (ModuleCat.{u} R) (univIso X).hom).Additive
  derivedEquivalence E

end OneStratum

section OneStratum

variable (X : TopCat.{u}) (R : Type u) [Ring R]
  [HasDerivedCategory (X.Sheaf (ModuleCat.{u} R))]
  [h : ∀ i, HasDerivedCategory
    ((TopCat.of ((oneStratum X).stratum i)).Sheaf (ModuleCat.{u} R))]

/-- The functors `i_S^* = i_S^!` and `i_{S!} = i_{S*}` of the trivial stratification of `X` (one
stratum `S = X`): the derived restriction to `S` and its inverse. -/
def oneStratumStrataFunctors : (oneStratum X).StrataFunctors R :=
  letI : HasDerivedCategory ((TopCat.of (univ : Set X)).Sheaf (ModuleCat.{u} R)) :=
    h PUnit.unit
  { iUpperStar _ := (derivedRestrictUniv X R).functor
    homologyIso _ n K :=
      mapDerivedHomologyIso (TopCat.Sheaf.pullback (ModuleCat.{u} R) (univIso X).hom) n K
    iLowerShriek _ := (derivedRestrictUniv X R).inverse
    iUpperShriek _ := (derivedRestrictUniv X R).functor
    adjShriek _ := (derivedRestrictUniv X R).symm.toAdjunction
    iLowerShriekCompIso _ := (derivedRestrictUniv X R).counitIso
    isZero_iUpperStar_iLowerShriek h := absurd (Subsingleton.elim (α := PUnit) _ _) h
    exists_iLowerShriek_iso _ K _ :=
      ⟨(derivedRestrictUniv X R).functor.obj K, ⟨((derivedRestrictUniv X R).unitIso.app K).symm⟩⟩ }

end OneStratum

attribute [local instance] HasDerivedCategory.standard in
/-- The strata functors of the trivial stratification of the complex line `ℂ`, with integer
coefficients and Mathlib's standard derived categories (BBD 2.1.2 with one stratum). -/
def complexLineStrataFunctors : (oneStratum (TopCat.of ℂ)).StrataFunctors ℤ :=
  oneStratumStrataFunctors _ _

end

end TopCat.Stratification
