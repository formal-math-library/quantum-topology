import Canon.Lemmas.AdicSpace.InvariantSections

/-!
# Changing the element that cuts out the locus

Two automorphisms with one underlying ring automorphism, for two elements with one radical, give
isomorphic quotient spaces: the orbit spaces are homeomorphic, the invariant sections agree, and so
do the valuations and the structure maps.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology StalkValuation

universe u v

namespace Spa.LocusAutomorphism

variable {A : Type u} [CommRing A] [TopologicalSpace A] {P : HuberPair A} {u u' : A}
  (g : LocusAutomorphism P u) (g' : LocusAutomorphism P u')

/-- The quotient space of `g` over a field of fractions `E` of a ring fixed by it. -/
def space {O : Type*} {E : Type v} [CommRing O] [Field E] [Algebra O E] [IsFractionRing O E]
    (ι : O →+* A) (hι : ∀ a ∈ nonZeroDivisors O, u ∈ (Ideal.span {ι a}).radical)
    (hfix : ∀ a, g.toRingEquiv (ι a) = ι a) : AlgebraicGeometry.ValuedPresheafedSpaceOver.{u} E where
  carrier := TopCat.of g.OrbitSpace
  presheaf := g.presheaf
  valuation := g.valuation
  structureMap := g.structureMap ι hι hfix (⊤ : Opens g.OrbitSpace)

variable (hu : (Ideal.span {u}).radical = (Ideal.span {u'}).radical)

include hu in
/-- A point of one locus is a point of the other. -/
theorem not_vle_zero_change {x : Spa P} (hx : ¬ x.1.vle u 0) : ¬ x.1.vle u' 0 :=
  not_vle_zero_of_mem_radical
    (hu.le (Ideal.le_radical (Ideal.mem_span_singleton_self _))) hx

include hu in
/-- A presentation adapted to one element is adapted to the other. -/
theorem isAdapted_change {p : RationalPresentation A} (hp : p.IsAdapted u) : p.IsAdapted u' := by
  obtain ⟨k, hk⟩ := hu.le (Ideal.le_radical (Ideal.mem_span_singleton_self u))
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hk
  refine isUnit_of_mul_isUnit_right (x := algebraMap A p.AwayRing e) ?_
  rw [← map_mul, he, map_pow]
  exact hp.pow k

/-- A point of the first locus, as a point of the second. -/
def changePoint (y : {x : Spa P // ¬ x.1.vle u 0}) : {x : Spa P // ¬ x.1.vle u' 0} :=
  ⟨y.1, not_vle_zero_change hu y.2⟩

variable (hg : g.toRingEquiv = g'.toRingEquiv)

include hg in
/-- The two automorphisms have the same orbits. -/
theorem proj_changePoint {y z : {x : Spa P // ¬ x.1.vle u 0}} (h : g.proj y = g.proj z) :
    g'.proj (changePoint hu y) = g'.proj (changePoint hu z) := by
  obtain ⟨n, hn⟩ := (g.proj_eq_proj_iff y z).1 h
  refine (g'.proj_eq_proj_iff _ _).2 ⟨n, ?_⟩
  rw [← hg]
  exact hn

/-- The map of orbit spaces. -/
def changeMap : g.OrbitSpace → g'.OrbitSpace :=
  Quotient.lift (fun y => g'.proj (changePoint hu y))
    fun _ _ h => g.proj_changePoint g' hu hg (Quotient.sound h)

/-- The map of orbit spaces is continuous. -/
theorem continuous_changeMap : Continuous (g.changeMap g' hu hg) := by
  refine Continuous.quotient_lift ?_ _
  exact continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)

/-- The homeomorphism of orbit spaces. -/
def changeHomeomorph : g.OrbitSpace ≃ₜ g'.OrbitSpace where
  toFun := g.changeMap g' hu hg
  invFun := g'.changeMap g hu.symm hg.symm
  left_inv z := Quotient.inductionOn z fun _ => rfl
  right_inv z := Quotient.inductionOn z fun _ => rfl
  continuous_toFun := g.continuous_changeMap g' hu hg
  continuous_invFun := g'.continuous_changeMap g hu.symm hg.symm

/-- Preimages correspond. -/
theorem preimage_change (W : Set g'.OrbitSpace) :
    g.preimage (g.changeMap g' hu hg ⁻¹' W) = g'.preimage W := by
  ext x
  exact ⟨fun ⟨y, hy, e⟩ => ⟨changePoint hu y, hy, e⟩,
    fun ⟨y, hy, e⟩ => ⟨changePoint hu.symm y, hy, e⟩⟩

/-- An index for the first quotient, as one for the second. -/
def changeIndex {W : Set g'.OrbitSpace} (q : g.Index (g.changeMap g' hu hg ⁻¹' W)) : g'.Index W :=
  ⟨q.1, isAdapted_change hu q.2.1, q.2.2.trans (g.preimage_change g' hu hg W).le⟩

/-- An index for the second quotient, as one for the first. -/
def changeIndexInv {W : Set g'.OrbitSpace} (q : g'.Index W) :
    g.Index (g.changeMap g' hu hg ⁻¹' W) :=
  ⟨q.1, isAdapted_change hu.symm q.2.1, q.2.2.trans (g.preimage_change g' hu hg W).ge⟩

/-- The sections of the second quotient pulled back to the first. -/
def changeSections (W : Set g'.OrbitSpace) :
    g'.invariantSections W →+* g.invariantSections (g.changeMap g' hu hg ⁻¹' W) where
  toFun f := ⟨fun q => f.1 (g.changeIndex g' hu hg q), fun p q ψ hψ hh => by
    refine f.2 (g.changeIndex g' hu hg p) (g.changeIndex g' hu hg q) ψ hψ ?_
    obtain h | ⟨h₁, h₂⟩ := hh
    · exact Or.inl h
    · refine Or.inr ⟨?_, ?_⟩
      · have e : g'.pullback = g.pullback := funext fun x => Subtype.ext <| by
          show x.1.comap _ = x.1.comap _
          rw [hg]
        rw [e]; exact h₁
      · rw [← hg]; exact h₂⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Pulling sections back is a bijection. -/
theorem bijective_changeSections (W : Set g'.OrbitSpace) :
    Function.Bijective (g.changeSections g' hu hg W) := by
  refine ⟨fun f h e => Subtype.ext (funext fun q => ?_), fun f => ⟨⟨fun q =>
    f.1 (g.changeIndexInv g' hu hg q), fun p q ψ hψ hh => ?_⟩, rfl⟩⟩
  · exact congrFun (congrArg Subtype.val e) (g.changeIndexInv g' hu hg q)
  · refine f.2 (g.changeIndexInv g' hu hg p) (g.changeIndexInv g' hu hg q) ψ hψ ?_
    obtain h | ⟨h₁, h₂⟩ := hh
    · exact Or.inl h
    · refine Or.inr ⟨?_, ?_⟩
      · have e : g.pullback = g'.pullback := funext fun x => Subtype.ext <| by
          show x.1.comap _ = x.1.comap _
          rw [hg]
        rw [e]; exact h₁
      · rw [hg]; exact h₂

/-- The map of presheafed spaces. -/
def changeHom {O : Type*} {E : Type v} [CommRing O] [Field E] [Algebra O E] [IsFractionRing O E]
    (ι : O →+* A) (hι : ∀ a ∈ nonZeroDivisors O, u ∈ (Ideal.span {ι a}).radical)
    (hfix : ∀ a, g.toRingEquiv (ι a) = ι a)
    (hι' : ∀ a ∈ nonZeroDivisors O, u' ∈ (Ideal.span {ι a}).radical)
    (hfix' : ∀ a, g'.toRingEquiv (ι a) = ι a) :
    (g.space (E := E) ι hι hfix).toPresheafedSpace ⟶
      (g'.space (E := E) ι hι' hfix').toPresheafedSpace where
  base := TopCat.ofHom ⟨g.changeMap g' hu hg, g.continuous_changeMap g' hu hg⟩
  c :=
    { app := fun W => ⟨g.changeSections g' hu hg (W.unop.1 : Set g'.OrbitSpace), by
        refine continuous_induced_rng.2 (continuous_pi fun q => ?_)
        exact (continuous_apply (g.changeIndex g' hu hg q)).comp
          (continuous_subtype_val
            (p := (· ∈ g'.invariantSections (W.unop.1 : Set g'.OrbitSpace))))⟩
      naturality := fun _ _ _ => rfl }

include g g' hu hg in
/-- The quotient spaces for two elements with one radical are isomorphic over `E`, valuations
included. -/
theorem exists_iso_of_radical_eq {O : Type*} {E : Type v} [CommRing O] [Field E] [Algebra O E]
    [IsFractionRing O E] (ι : O →+* A)
    (hι : ∀ a ∈ nonZeroDivisors O, u ∈ (Ideal.span {ι a}).radical)
    (hfix : ∀ a, g.toRingEquiv (ι a) = ι a)
    (hι' : ∀ a ∈ nonZeroDivisors O, u' ∈ (Ideal.span {ι a}).radical)
    (hfix' : ∀ a, g'.toRingEquiv (ι a) = ι a) :
    ∃ f : (g.space (E := E) ι hι hfix).toPresheafedSpace ⟶
        (g'.space (E := E) ι hι' hfix').toPresheafedSpace,
      IsHomeomorph f.base ∧ (∀ W, Function.Bijective (f.c.app W)) ∧
      (∀ e, f.c.app (op ⊤) ((g'.space (E := E) ι hι' hfix').structureMap e) =
        (g.space (E := E) ι hι hfix).structureMap e) ∧
      ∀ (z : (g.space (E := E) ι hι hfix).carrier)
        (W : Opens (g'.space (E := E) ι hι' hfix').carrier) (hz : f.base z ∈ W)
        (a b : (g'.space (E := E) ι hι' hfix').presheaf.obj (op W)),
        ((g.space (E := E) ι hι hfix).valuation z).vle
          (TopCat.Presheaf.germ (C := CommRingCat) ((g.space (E := E) ι hι hfix).presheaf ⋙
            forget₂ TopCommRingCat CommRingCat) ((Opens.map f.base).obj W) z hz (f.c.app (op W) a))
          (TopCat.Presheaf.germ (C := CommRingCat) ((g.space (E := E) ι hι hfix).presheaf ⋙
            forget₂ TopCommRingCat CommRingCat) ((Opens.map f.base).obj W) z hz (f.c.app (op W) b)) ↔
        ((g'.space (E := E) ι hι' hfix').valuation (f.base z)).vle
          (TopCat.Presheaf.germ (C := CommRingCat) ((g'.space (E := E) ι hι' hfix').presheaf ⋙
            forget₂ TopCommRingCat CommRingCat) W (f.base z) hz a)
          (TopCat.Presheaf.germ (C := CommRingCat) ((g'.space (E := E) ι hι' hfix').presheaf ⋙
            forget₂ TopCommRingCat CommRingCat) W (f.base z) hz b) := by
  refine ⟨g.changeHom g' hu hg ι hι hfix hι' hfix',
    (g.changeHomeomorph g' hu hg).isHomeomorph,
    fun W => g.bijective_changeSections g' hu hg (W.unop.1 : Set g'.OrbitSpace), fun e => rfl, ?_⟩
  intro z
  induction z using Quotient.inductionOn with
  | h y =>
    intro W hz a b
    refine (g.valuation_germ_iff (W := (Opens.map (g.changeHom g' hu hg (E := E) ι hι hfix hι'
      hfix').base).obj W) y hz (g.changeSections g' hu hg (W.1 : Set g'.OrbitSpace) a)
      (g.changeSections g' hu hg (W.1 : Set g'.OrbitSpace) b)).trans ?_
    refine Iff.trans ?_ (g'.valuation_germ_iff (W := W) (changePoint hu y) hz a b).symm
    let W₀ : Opens g.OrbitSpace := (Opens.map (g.changeHom g' hu hg (E := E) ι hι hfix hι'
      hfix').base).obj W
    have hy : y.1 ∈ g.preimage (W₀ : Set g.OrbitSpace) := ⟨y, hz, rfl⟩
    have hy' : (changePoint hu y).1 ∈ g'.preimage (W.1 : Set g'.OrbitSpace) :=
      ⟨changePoint hu y, hz, rfl⟩
    have e : ∀ c : g'.invariantSections (W.1 : Set g'.OrbitSpace),
        g.evalOn W₀.isOpen hy (g.changeSections g' hu hg (W.1 : Set g'.OrbitSpace) c) = g'.evalOn W.isOpen hy' c := fun c =>
      g'.evalAt_restrict subset_rfl
        (g'.exists_index W.isOpen hy').choose
        (g.changeIndex g' hu hg (g.exists_index W₀.isOpen hy).choose)
        (g'.exists_index W.isOpen hy').choose_spec
        (g.exists_index W₀.isOpen hy).choose_spec c
    exact Iff.of_eq (congrArg₂ (fun s t => vK y.1 s ≤ vK y.1 t) (e a) (e b))

end Spa.LocusAutomorphism
