/-
Models of Shimura varieties of tori.
-/
import Canon.Lemmas.ComplementaryLemmas.Shimura.TorusTower

/-!
# Towers for Shimura varieties of tori

Let `G` be commutative over the finite adeles and let `G(ℂ)` commute with `h`. A homomorphism `χ`
from the automorphisms of the complex numbers to the adelic points of `G` that factors through the
roots of unity of some order and reaches all points at each level gives a tower for the Shimura
variety of `G`, on which the automorphisms translate the points by `χ`. Its ring at a level consists
of the functions on the points that are compatible with `χ`, which form a field.

* `ComplementaryLemmas.TorusTower.finite_shimuraPoints`: there are finitely many points at each level.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct ShimuraDatum
open LinearMap.GeneralLinearGroup ComplementaryLemmas.EquivariantFunctions ComplementaryLemmas.AlgebraicSubgroup
open LinearMap (GeneralLinearGroup)
open scoped IsDedekindDomain.FiniteAdeleRing IsMulCommutative

namespace ComplementaryLemmas.TorusTower

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V}

section Model

variable {χ : (ℂ ≃ₐ[ℚ] ℂ) →* G.points 𝔸ᶠ[ℤ, ℚ]} (hχ : ∀ K, IsCyclotomic χ (ratLevel G K))
include hχ

/-- The ring of the model is a field. -/
theorem isField_towerRing : IsField (towerRing χ) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg (fun f : towerRing χ => f.1 1) h)⟩
  mul_comm := mul_comm
  mul_inv_cancel {f} hf := by
    obtain ⟨K, hK⟩ := (mem_towerRing χ).1 f.2
    obtain ⟨g, hg⟩ := (hχ K).isField.mul_inv_cancel (a := ⟨f.1, hK⟩) fun h =>
      hf (Subtype.ext (congrArg (fun f : levelRing χ K => f.1) h))
    exact ⟨⟨g.1, levelRing_le χ K g.2⟩,
      Subtype.ext (congrArg (fun f : levelRing χ K => f.1) hg)⟩

/-- The quotient of the model by a level is finite over the base field. -/
theorem locallyOfFiniteType (K : levels G) : LocallyOfFiniteType
    (Spec.map (CommRingCat.ofHom (algebraMap base (levelRing χ K)))) := by
  have := (hχ K).finite
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)

variable [IsMulCommutative (G.points 𝔸ᶠ[ℤ, ℚ])]

/-- The projection to the quotient by a level is universal among the invariant morphisms. -/
theorem existsUnique_comp_eq (K : levels G) {Y : Scheme} (f : Spec (.of (towerRing χ)) ⟶ Y)
    (hf : ∀ k : G.points 𝔸ᶠ[ℤ, ℚ], (k : GeneralLinearGroup 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V)) ∈ K.1 →
      (act χ (.op k)).hom ≫ f = f) : ∃! g : Spec (.of (levelRing χ K)) ⟶ Y,
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (levelRing_le χ K)).toRingHom) ≫ g = f := by
  let _ : Field (towerRing χ) := (isField_towerRing hχ).toField
  let _ : Field (levelRing χ K) := (hχ K).isField.toField
  refine FieldQuotient.existsUnique_map_comp_eq (L := towerRing χ) (F := levelRing χ K)
    (Subalgebra.inclusion (levelRing_le χ K)).toRingHom
    (Γ := {γ | ∃ k : G.points 𝔸ᶠ[ℤ, ℚ],
      (k : GeneralLinearGroup 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V)) ∈ K.1 ∧ (translate χ k).toRingHom = γ})
    (fun x hx => ?_) f ?_
  · exact ⟨⟨x.1, mem_levelRing χ fun k hk => hx _ ⟨k, hk, rfl⟩⟩, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact hf k hk

variable (χ) in
/-- The scheme of a level over the base field. -/
abbrev levelOver (K : levels G) : Spec (.of (levelRing χ K)) ⟶ Spec (.of base) :=
  Spec.map (CommRingCat.ofHom (algebraMap base (levelRing χ K)))

omit hχ [IsMulCommutative (G.points 𝔸ᶠ[ℤ, ℚ])] in
variable (χ) in
/-- The values of functions at an element of the group, as a point of the quotient by a level. -/
def point (K : levels G) (t : G.points 𝔸ᶠ[ℤ, ℚ]) : Scheme.PointsOver base (levelOver χ K) :=
  ⟨Spec.map (CommRingCat.ofHom ((Pi.evalAlgHom base (fun _ => ℂ) t).comp
    (levelRing χ K).val).toRingHom), by
      rw [← Spec.map_comp]
      rfl⟩

omit hχ in
variable (χ) in
/-- The point of the quotient by a level that belongs to a point of `Sh_K(ℂ)`. -/
def ofShimuraPoints (K : levels G) (x : ShimuraPoints G h K.1) :
    Scheme.PointsOver base (levelOver χ K) :=
  Quot.lift (fun p : shimuraDomain G h × G.points 𝔸ᶠ[ℤ, ℚ] => point χ K p.2) (fun p p' hp =>
    Subtype.ext <| congrArg Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun f => by
      have h1 := f.2.2 p.2 _ (mem_of_mk_eq (Quot.sound hp))
      rw [mul_inv_cancel_left] at h1
      exact h1.symm) x

/-- The points of the quotient by a level are the points of `Sh_K(ℂ)`. -/
theorem bijective_ofShimuraPoints (hh : ∀ g ∈ G.points ℂ, conjHodge h g = h.hodgeActionC)
    (K : levels G) : Function.Bijective (ofShimuraPoints χ K : ShimuraPoints G h K.1 → _) := by
  constructor
  · intro x y hxy
    induction x using Quot.ind with | mk p =>
    induction y using Quot.ind with | mk p' =>
    refine mk_eq_of_mem hh ((hχ K).mem_of_forall_eq fun f hf => ?_)
    have h1 := Spec.map_injective (congrArg Subtype.val hxy)
    exact congrArg (fun g => g.hom ⟨f, hf⟩) h1
  · intro x
    obtain ⟨φ, hφ⟩ := Spec.map_surjective x.1
    have hφ' : ∀ e : base, φ.hom (algebraMap base (levelRing χ K) e) = algebraMap base ℂ e := by
      have h1 := x.2
      rw [← hφ, ← Spec.map_comp] at h1
      exact fun e => congrArg (fun g => g.hom e) (Spec.map_injective h1)
    obtain ⟨t, ht⟩ := (hχ K).exists_eval ⟨φ.hom, hφ'⟩
    refine ⟨ShimuraPoints.mkConj 1 t, Subtype.ext ?_⟩
    rw [← hφ]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun f => (ht f).symm))

/-- There are finitely many points of `Sh_K(ℂ)`. -/
theorem finite_shimuraPoints (hh : ∀ g ∈ G.points ℂ, conjHodge h g = h.hodgeActionC)
    (K : levels G) : Finite (ShimuraPoints G h K.1) := by
  have := (hχ K).finite_quotient
  refine Finite.of_surjective
    (fun u : G.points 𝔸ᶠ[ℤ, ℚ] ⧸ ratLevel G K => ShimuraPoints.mkConj 1 u.out) fun x => ?_
  induction x using Quot.ind with | mk p =>
  exact ⟨p.2, mk_eq_of_mem hh (QuotientGroup.eq.1 (Quotient.out_eq' _))⟩

omit hχ [IsMulCommutative (G.points 𝔸ᶠ[ℤ, ℚ])] in
variable (χ) in
/-- The projection from the model to its quotient by a level. -/
abbrev proj (K : levels G) : Spec (.of (towerRing χ)) ⟶ Spec (.of (levelRing χ K)) :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (levelRing_le χ K)).toRingHom)

omit hχ [IsMulCommutative (G.points 𝔸ᶠ[ℤ, ℚ])] in
variable (χ) in
/-- The map between the quotients by two levels. -/
abbrev transition {K L : levels G} (hKL : K ≤ L) :
    Spec (.of (levelRing χ K)) ⟶ Spec (.of (levelRing χ L)) :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (levelRing_anti χ hKL)).toRingHom)

omit hχ in
/-- The points of the quotients are compatible. -/
theorem ofShimuraPoints_transition {K L : levels G} (hKL : K ≤ L) (x : ShimuraPoints G h K.1) :
    (ofShimuraPoints χ K x).1 ≫ transition χ hKL =
      (ofShimuraPoints χ L (ShimuraPoints.map hKL x)).1 := by
  induction x using Quot.ind
  exact (Spec.map_comp _ _).symm

variable (χ) in
omit hχ [IsMulCommutative (G.points 𝔸ᶠ[ℤ, ℚ])] in
/-- The structure morphism of the model. -/
abbrev towerOver : Spec (.of (towerRing χ)) ⟶ Spec (.of base) :=
  Spec.map (CommRingCat.ofHom (algebraMap base (towerRing χ)))

omit hχ [IsMulCommutative (G.points 𝔸ᶠ[ℤ, ℚ])] in
/-- The projections are morphisms over the base field. -/
theorem proj_over (K : levels G) : proj χ K ≫ levelOver χ K = towerOver χ := by
  rw [← Spec.map_comp]
  rfl

omit hχ [IsMulCommutative (G.points 𝔸ᶠ[ℤ, ℚ])] in
/-- The projections are compatible. -/
theorem proj_transition {K L : levels G} (hKL : K ≤ L) :
    proj χ K ≫ transition χ hKL = proj χ L := by
  rw [← Spec.map_comp]
  rfl

omit hχ [IsMulCommutative (G.points 𝔸ᶠ[ℤ, ℚ])] in
/-- The image of a point of the model in its quotient by a level. -/
def levelPoint (x : Scheme.PointsOver base (towerOver χ)) (K : levels G) :
    Scheme.PointsOver base (levelOver χ K) :=
  ⟨x.1 ≫ proj χ K, by rw [Category.assoc, proj_over, x.2]⟩

omit hχ [IsMulCommutative (G.points 𝔸ᶠ[ℤ, ℚ])] in
/-- The images of a point of the model are compatible. -/
theorem levelPoint_transition (x : Scheme.PointsOver base (towerOver χ)) {K L : levels G}
    (hKL : K ≤ L) : (levelPoint x K).1 ≫ transition χ hKL = (levelPoint x L).1 :=
  (Category.assoc _ _ _).trans (congrArg (x.1 ≫ ·) (proj_transition hKL))

variable (hh : ∀ g ∈ G.points ℂ, conjHodge h g = h.hodgeActionC)
include hh

/-- The points of the quotient by a level are the points of `Sh_K(ℂ)`. -/
def levelEquiv (K : levels G) : Scheme.PointsOver base (levelOver χ K) ≃ ShimuraPoints G h K.1 :=
  (Equiv.ofBijective _ (bijective_ofShimuraPoints hχ hh K)).symm

/-- A point of the quotient is recovered from its point of `Sh_K(ℂ)`. -/
theorem ofShimuraPoints_levelEquiv (K : levels G) (x : Scheme.PointsOver base (levelOver χ K)) :
    ofShimuraPoints χ K (levelEquiv hχ hh K x) = x :=
  (Equiv.ofBijective _ (bijective_ofShimuraPoints hχ hh K)).apply_symm_apply x

/-- The points of the quotients are compatible. -/
theorem map_levelEquiv {K L : levels G} (hKL : K ≤ L)
    {x : Scheme.PointsOver base (levelOver χ K)} {y : Scheme.PointsOver base (levelOver χ L)}
    (e : x.1 ≫ transition χ hKL = y.1) :
    ShimuraPoints.map hKL (levelEquiv hχ hh K x) = levelEquiv hχ hh L y := by
  refine (bijective_ofShimuraPoints hχ hh L).1 (Subtype.ext ?_)
  refine (ofShimuraPoints_transition hKL _).symm.trans ?_
  rw [ofShimuraPoints_levelEquiv, ofShimuraPoints_levelEquiv, e]

/-- The family of points of `Sh_K(ℂ)` that belongs to a point of the model. -/
def toInfiniteLevel (x : Scheme.PointsOver base (towerOver χ)) : InfiniteLevel G h :=
  ⟨fun K => levelEquiv hχ hh K (levelPoint x K),
    fun _ _ hK => map_levelEquiv hχ hh hK (levelPoint_transition x hK)⟩

omit hχ [IsMulCommutative (G.points 𝔸ᶠ[ℤ, ℚ])] hh in
variable (χ) in
/-- The spectrum of the ring of the model is the limit of its quotients. -/
def isLimit : IsLimit (Scheme.Spec.mapCone (coneRightOpOfCocone (cocone χ))) :=
  isLimitOfPreserves Scheme.Spec (isLimitConeRightOpOfCocone _ (isColimit χ))

/-- The points of the model are the points of the Shimura variety at infinite level. -/
theorem bijective_toInfiniteLevel :
    Function.Bijective (toInfiniteLevel hχ hh : _ → InfiniteLevel G h) := by
  constructor
  · intro x y hxy
    refine Subtype.ext ((isLimit χ).hom_ext fun K => ?_)
    have h1 := congrArg (fun z : InfiniteLevel G h => z.1 K) hxy
    exact congrArg Subtype.val ((levelEquiv hχ hh K).injective h1)
  · intro y
    let c : Cone ((diagram χ).rightOp ⋙ Scheme.Spec) :=
      { pt := Spec (.of ℂ)
        π :=
          { app K := (ofShimuraPoints χ K (y.1 K)).1
            naturality K L f := (Category.id_comp _).trans
              ((congrArg (fun z => (ofShimuraPoints χ L z).1) (y.2 L K f.le)).symm.trans
                (ofShimuraPoints_transition f.le (y.1 K)).symm) } }
    obtain ⟨x, hx⟩ : ∃ x : Spec (.of ℂ) ⟶ Spec (.of (towerRing χ)),
        ∀ K, x ≫ proj χ K = (ofShimuraPoints χ K (y.1 K)).1 :=
      ⟨(isLimit χ).lift c, (isLimit χ).fac c⟩
    obtain ⟨K₀⟩ := nonempty_levels (G := G)
    refine ⟨⟨x, ?_⟩, Subtype.ext (funext fun K => ?_)⟩
    · rw [← proj_over K₀, ← Category.assoc, hx, (ofShimuraPoints χ K₀ (y.1 K₀)).2]
    · exact (Equiv.ofBijective _ (bijective_ofShimuraPoints hχ hh K)).symm_apply_eq.2
        (Subtype.ext (hx K))

omit hχ hh in
/-- Conjugation does not change a level. -/
theorem map_conj (g : G.points 𝔸ᶠ[ℤ, ℚ]) (K : levels G) : K.1.map (MulAut.conj
    (g : GeneralLinearGroup 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V))).toMonoidHom = K.1 := by
  have h1 (k) (hk : k ∈ K.1) : MulAut.conj
      (g : GeneralLinearGroup 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V)) k = k := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    exact congrArg Subtype.val (mul_comm g ⟨k, K.2.1 hk⟩)
  refine le_antisymm ?_ fun k hk => ⟨k, hk, h1 k hk⟩
  rintro _ ⟨k, hk, rfl⟩
  exact (h1 k hk).symm ▸ hk

/-- The point of `Sh_K(ℂ)` that belongs to a point of the model is determined by the values of the
functions of the level. -/
theorem levelEquiv_levelPoint_iff {K : levels G} {x : Scheme.PointsOver base (towerOver χ)}
    {φ : towerRing χ →+* ℂ} (hφ : Spec.map (CommRingCat.ofHom φ) = x.1)
    (p : shimuraDomain G h × G.points 𝔸ᶠ[ℤ, ℚ]) :
    levelEquiv hχ hh K (levelPoint x K) = Quot.mk _ p ↔
      ∀ f (hf : f ∈ levelRing χ K), φ ⟨f, levelRing_le χ K hf⟩ = f p.2 := by
  have h1 : (levelPoint x K).1 = Spec.map (CommRingCat.ofHom
      (φ.comp (Subalgebra.inclusion (levelRing_le χ K)).toRingHom)) := by
    change x.1 ≫ proj χ K = _
    rw [← hφ, ← Spec.map_comp]
    rfl
  refine (Equiv.ofBijective _ (bijective_ofShimuraPoints hχ hh K)).symm_apply_eq.trans
    (Subtype.ext_iff.trans ?_)
  rw [h1]
  refine Spec.map_inj.trans ⟨fun h2 f hf => congrArg (fun g => g.hom ⟨f, hf⟩) h2, fun h2 => ?_⟩
  exact CommRingCat.hom_ext (RingHom.ext fun f => h2 f.1 f.2)

/-- The bijection with the points at infinite level is compatible with the action of the group. -/
theorem toInfiniteLevel_act (g : G.points 𝔸ᶠ[ℤ, ℚ]) {x y : Scheme.PointsOver base (towerOver χ)}
    (hxy : y.1 = x.1 ≫ (act χ (.op g)).hom) :
    (toInfiniteLevel hχ hh y : InfiniteLevel G h) = (toInfiniteLevel hχ hh x).hecke g := by
  refine Subtype.ext (funext fun K => ?_)
  have hm : K.1.map (MulAut.conj
      (g : GeneralLinearGroup 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V))).toMonoidHom ∈ levels G := by
    rw [map_conj]
    exact K.2
  obtain ⟨p, hp⟩ := Quot.exists_rep ((toInfiniteLevel hχ hh x).1 ⟨_, hm⟩)
  have h1 : ((toInfiniteLevel hχ hh x).hecke g).1 K = Quot.mk _ (p.1, p.2 * g) :=
    congrArg (ShimuraPoints.hecke g K.1) hp.symm
  obtain ⟨φ, hφ⟩ := Spec.map_surjective x.1
  have h2 := (levelEquiv_levelPoint_iff hχ hh (K := ⟨_, hm⟩) (φ := φ.hom) hφ p).1 hp.symm
  rw [h1]
  refine (levelEquiv_levelPoint_iff hχ hh (φ := φ.hom.comp (translate χ g).toRingHom) ?_ _).2
    fun f hf => ?_
  · rw [hxy, ← hφ, act_hom, ← Spec.map_comp]
    rfl
  · exact h2 _ (levelRing_anti χ (K := ⟨_, hm⟩) (map_conj g K).le (translate_mem χ hf g))

omit hχ hh in
/-- The group acts over the base field. -/
theorem act_over (g) : (act χ g).hom ≫ towerOver χ = towerOver χ :=
  (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun e =>
    (translate χ g.unop).commutes e)))

omit hχ hh in
/-- The projection to the quotient by a level is invariant under the level. -/
theorem act_proj (K : levels G) {k : G.points 𝔸ᶠ[ℤ, ℚ]}
    (hk : (k : GeneralLinearGroup 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V)) ∈ K.1) :
    (act χ (.op k)).hom ≫ proj χ K = proj χ K :=
  (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun f =>
    translate_of_mem χ hk f.2)))

end Model

end ComplementaryLemmas.TorusTower
