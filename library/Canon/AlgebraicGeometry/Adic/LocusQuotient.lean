import Canon.AlgebraicGeometry.Adic.AdicSpace.Affinoid
import Canon.AlgebraicGeometry.FarguesFontaine.Basic

/-!
# Quotient of an open locus of an adic spectrum by an automorphism

For a Huber pair `(A, A⁺)`, an element `u` of `A` and an automorphism `Φ` of `(A, A⁺)` preserving
the locus `Y = {|u| ≠ 0}` of `Spa(A, A⁺)`, this file divides `Y` by the action of `Φ^ℤ`: the orbit
space and the rational subsets inside the preimage of a set of orbits.

A presentation `(T, s)` is adapted to `u` when `u` is invertible in `A[1/s]`; its rational subset
then lies in `Y`, and every point of an open subset of `Y` has such a neighbourhood inside it.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology StalkValuation

universe u v

namespace AlgebraicGeometry

/-- A space with a presheaf of topological rings, a valuation on each stalk and a ring map from
`E` to the global sections. -/
structure ValuedPresheafedSpaceOver (E : Type v) [CommRing E] extends
    PresheafedSpace.{u} TopCommRingCat.{u} where
  /-- The valuation on the stalk at a point. -/
  valuation (x : carrier) :
    ValuativeRel
      (TopCat.Presheaf.stalk (C := CommRingCat) (presheaf ⋙ forget₂ TopCommRingCat CommRingCat) x)
  /-- The structure map to the global sections. -/
  structureMap : E →+* presheaf.obj (op ⊤)

end AlgebraicGeometry

namespace Spa

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- An automorphism of `(A, A⁺)` that maps the locus `{|u| ≠ 0}` onto itself. -/
structure LocusAutomorphism (P : HuberPair A) (u : A) where
  /-- The ring automorphism. -/
  toRingEquiv : A ≃+* A
  continuous_toRingEquiv : Continuous toRingEquiv
  continuous_symm : Continuous toRingEquiv.symm
  map_plus : P.plus.map (toRingEquiv : A →+* A) = P.plus
  radical_eq : (Ideal.span {toRingEquiv u}).radical = (Ideal.span {u}).radical

/-- A presentation `(T, s)` with `u` invertible in `A[1/s]`. -/
def RationalPresentation.IsAdapted (p : RationalPresentation A) (u : A) : Prop :=
  IsUnit (algebraMap A p.AwayRing u)

variable {P : HuberPair A} {u : A}

/-- If `c` lies in the radical of `(d)` and `|c(x)| ≠ 0`, then `|d(x)| ≠ 0`. -/
theorem not_vle_zero_of_mem_radical {x : Spa P} {c d : A}
    (h : c ∈ (Ideal.span {d}).radical) (hc : ¬ x.1.vle c 0) : ¬ x.1.vle d 0 := by
  intro hd
  let _ := x.1
  obtain ⟨k, hk⟩ := h
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hk
  refine hc (ValuativeRel.valuation_eq_zero_iff.1 (eq_zero_of_pow_eq_zero (n := k) ?_))
  rw [← map_pow, ← he, map_mul, ValuativeRel.valuation_eq_zero_iff.2 hd, mul_zero]

namespace LocusAutomorphism

variable (g : LocusAutomorphism P u)

/-- The point `x ∘ Φ`. -/
def pullback (x : Spa P) : Spa P :=
  ⟨x.1.comap (g.toRingEquiv : A →+* A),
    fun b => (x.2.1 (g.toRingEquiv b)).preimage g.continuous_toRingEquiv,
    fun a ha => (congrArg (x.1.vle _) (map_one (g.toRingEquiv : A →+* A))).mpr
      (x.2.2 _ (g.map_plus.le (Subring.mem_map.2 ⟨a, ha, rfl⟩)))⟩

/-- The inverse automorphism. -/
def symm : LocusAutomorphism P u where
  toRingEquiv := g.toRingEquiv.symm
  continuous_toRingEquiv := g.continuous_symm
  continuous_symm := g.continuous_toRingEquiv
  map_plus := by
    conv_lhs => rw [← g.map_plus]
    rw [Subring.map_map]
    convert Subring.map_id P.plus
    exact RingHom.ext g.toRingEquiv.symm_apply_apply
  radical_eq := by
    have h : ∀ c d : A, c ∈ (Ideal.span {d}).radical →
        g.toRingEquiv.symm c ∈ (Ideal.span {g.toRingEquiv.symm d}).radical := by
      rintro c d ⟨k, hk⟩
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hk
      exact ⟨k, Ideal.mem_span_singleton'.2
        ⟨g.toRingEquiv.symm e, by rw [← map_mul, he, map_pow]⟩⟩
    have h₁ := h _ _ (g.radical_eq.ge (Ideal.le_radical (Ideal.mem_span_singleton_self u)))
    have h₂ := h _ _ (g.radical_eq.le
      (Ideal.le_radical (Ideal.mem_span_singleton_self (g.toRingEquiv u))))
    rw [g.toRingEquiv.symm_apply_apply] at h₁ h₂
    apply le_antisymm <;> refine (Ideal.radical_isRadical _).radical_le_iff.2
      ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    · exact h₁
    · exact h₂

/-- `g.pullback` keeps the locus. -/
theorem pullback_mem {x : Spa P} (hx : ¬ x.1.vle u 0) : ¬ (g.pullback x).1.vle u 0 := by
  intro h
  refine not_vle_zero_of_mem_radical
    (g.radical_eq.ge (Ideal.le_radical (Ideal.mem_span_singleton_self u))) hx ?_
  have h' : x.1.vle (g.toRingEquiv u) (g.toRingEquiv 0) := h
  rwa [map_zero] at h'

/-- `g.pullback` is continuous. -/
theorem continuous_pullback : Continuous g.pullback := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  refine isOpen_generateFrom_of_mem ⟨(g.toRingEquiv a, g.toRingEquiv b), ?_⟩
  ext x
  show _ ↔ x.1.vle (g.toRingEquiv a) (g.toRingEquiv b) ∧
    ¬ x.1.vle (g.toRingEquiv b) (g.toRingEquiv 0)
  rw [map_zero]
  exact Iff.rfl

/-- The homeomorphism `φ : y ↦ y ∘ Φ` of the locus `{|u| ≠ 0}`. -/
def homeomorph : {x : Spa P // ¬ x.1.vle u 0} ≃ₜ {x : Spa P // ¬ x.1.vle u 0} where
  toFun y := ⟨g.pullback y.1, g.pullback_mem y.2⟩
  invFun y := ⟨g.symm.pullback y.1, g.symm.pullback_mem y.2⟩
  left_inv y := Subtype.ext <| Subtype.ext <| ValuativeRel.ext <| funext₂ fun a b => by
    show y.1.1.vle (g.toRingEquiv (g.toRingEquiv.symm a)) (g.toRingEquiv (g.toRingEquiv.symm b)) =
      y.1.1.vle a b
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  right_inv y := Subtype.ext <| Subtype.ext <| ValuativeRel.ext <| funext₂ fun a b => by
    show y.1.1.vle (g.toRingEquiv.symm (g.toRingEquiv a)) (g.toRingEquiv.symm (g.toRingEquiv b)) =
      y.1.1.vle a b
    rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  continuous_toFun := (g.continuous_pullback.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (g.symm.continuous_pullback.comp continuous_subtype_val).subtype_mk _

/-- The orbit space `Y / φ^ℤ` with the quotient topology. -/
def OrbitSpace : Type u :=
  Quotient (MulAction.orbitRel
    (Subgroup.zpowers (g.homeomorph.toEquiv : Equiv.Perm {x : Spa P // ¬ x.1.vle u 0}))
    {x : Spa P // ¬ x.1.vle u 0})

instance : TopologicalSpace g.OrbitSpace :=
  inferInstanceAs (TopologicalSpace (Quotient _))

/-- The projection `Y → Y / φ^ℤ`. -/
def proj (y : {x : Spa P // ¬ x.1.vle u 0}) : g.OrbitSpace :=
  Quotient.mk (MulAction.orbitRel _ _) y

/-- The preimage in `Spa(A, A⁺)` of a set of orbits. -/
def preimage (W : Set g.OrbitSpace) : Set (Spa P) :=
  Subtype.val '' (g.proj ⁻¹' W)

/-- Preimages of sets of orbits grow with the set. -/
theorem preimage_mono {W W' : Set g.OrbitSpace} (h : W' ⊆ W) : g.preimage W' ⊆ g.preimage W :=
  Set.image_mono fun _ hy => h hy

/-- The presentations adapted to `u` inside the preimage of `W`. -/
abbrev Index (W : Set g.OrbitSpace) : Type u :=
  {p : RationalPresentation A // p.IsAdapted u ∧ rationalOpen P p.T p.s ⊆ g.preimage W}

/-- The preimage of an open set of orbits is open. -/
theorem isOpen_preimage {W : Set g.OrbitSpace} (hW : IsOpen W) : IsOpen (g.preimage W) := by
  have hY : IsOpen {x : Spa P | ¬ x.1.vle u 0} :=
    isOpen_generateFrom_of_mem ⟨(u, u), Set.ext fun x =>
      and_iff_right ((x.1.vle_total u u).elim id id)⟩
  exact hY.isOpenMap_subtype_val _ (continuous_quotient_mk'.isOpen_preimage _ hW)

/-- Adapted rational subsets form a basis of the locus. -/
theorem exists_index {W : Set g.OrbitSpace} (hW : IsOpen W) {x : Spa P} (hx : x ∈ g.preimage W) :
    ∃ p : g.Index W, x ∈ rationalOpen P p.1.T p.1.s := by
  classical
  have hu : ¬ x.1.vle u 0 := by
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  obtain ⟨p, hxp, hpW⟩ := H_basis_holds P _ (g.isOpen_preimage hW) x hx
  have hq : ∃ (T : Finset A) (h : IsOpen (Ideal.span (T : Set A) : Set A)),
      x ∈ rationalOpen P T u := by
    have := P.isHuberRing
    obtain ⟨A₀, hA₀, I, hIfg, hI⟩ := P.isHuberRing.exists_isRingOfDefinition
    have h1 : IsOpen (((↑) : A₀ → A) ⁻¹' {a : A | ¬ x.1.vle u a}) :=
      (x.2.1 u).preimage continuous_subtype_val
    obtain ⟨n, hn⟩ := (isAdic_iff.1 hI).2 _ (h1.mem_nhds (show ¬ x.1.vle u (0 : A₀) from hu))
    obtain ⟨S, hS⟩ := Ideal.FG.pow (n := n) hIfg
    refine ⟨S.map (Function.Embedding.subtype _),
      isOpen_of_map_le hA₀ ((isAdic_iff.1 hI).1 n) ?_, fun t ht => ?_, hu⟩
    · rw [← hS, Ideal.map_span]
      refine Ideal.span_mono ?_
      rintro _ ⟨a, ha, rfl⟩
      exact Finset.mem_map_of_mem _ ha
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 ht
      have hlt : ¬ x.1.vle u a := hn (show a ∈ (I ^ n : Ideal A₀) from hS ▸ Ideal.subset_span ha)
      exact (x.1.vle_total a u).resolve_right hlt
  obtain ⟨T, hT, hxT⟩ := hq
  let r : RationalPresentation A := ⟨T, u, hT⟩
  have h := H_meet_isOpen_holds P p r
  refine ⟨⟨meet p r h, ?_, ?_⟩, ?_⟩
  · exact isUnit_refine r (meet p r h) p.s (meet_s_right p r h)
  · rw [rationalOpen_meet P p r h]
    exact Set.inter_subset_left.trans hpW
  · show x ∈ rationalOpen P (meet p r h).T (meet p r h).s
    rw [rationalOpen_meet P p r h]
    exact ⟨hxp, hxT⟩

end LocusAutomorphism

end Spa
