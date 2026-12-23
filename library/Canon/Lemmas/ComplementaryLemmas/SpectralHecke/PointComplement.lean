import Canon.ClassicalLanglands.GraphsComplement
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ProjectiveLineCharts
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Rigidification

/-!
# The complement of a rational point

The complement `X - x` of a rational point of a separated scheme and the restriction of local
systems to it.  On the projective line the complement of the origin lies in the second chart, and on
the affine line the coordinate is a unit on the complement of the origin.

## Main definitions

* `ComplementaryLemmas.SpectralHecke.inclusion x`: the inclusion of `X - x` in `X`.
* `ComplementaryLemmas.SpectralHecke.restriction x Z`: the restriction of local systems to `X - x`.

## Main results

* `ComplementaryLemmas.SpectralHecke.range_inclusion`
* `ComplementaryLemmas.SpectralHecke.exists_comp_chartIncl_one`
* `ComplementaryLemmas.SpectralHecke.isUnit_chartCoordinateAt`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open DerivedGeometry LanglandsStatement LanglandsStatement.ProjectiveLine InfinityCat

noncomputable section

namespace ComplementaryLemmas.SpectralHecke

/-- A map whose image lies in an open factors through it. -/
theorem exists_comp_eq {S : Scheme.{u}} {U V W : Over S} (c : V ⟶ W) [IsOpenImmersion c.left]
    (f : U ⟶ W) (h : Set.range f.left ⊆ Set.range c.left) : ∃ j : U ⟶ V, j ≫ c = f :=
  ⟨Over.homMk (IsOpenImmersion.lift c.left f.left h) (by
      rw [← Over.w c, IsOpenImmersion.lift_fac_assoc, Over.w f]),
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac c.left f.left h)⟩

section

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (Z : Prestack k)

/-- The complement `X - x` of a rational point. -/
abbrev complement : Over (Spec (CommRingCat.of k)) :=
  ClassicalLanglands.graphsComplement fun _ : Unit => x

/-- The inclusion of `X - x` in `X`. -/
abbrev inclusion : complement x ⟶ X :=
  ClassicalLanglands.graphsComplementι (fun _ : Unit => x) ≫ fst _ _

/-- The restriction of local systems to `X - x`. -/
abbrev restriction : (localSystems X Z).obj ⟶ (localSystems (complement x) Z).obj :=
  mappingFibration.precomp (chartDeRhamMap (inclusion x)) Z.obj

instance : IsOpenImmersion (inclusion x).left :=
  have : IsIso (fst X (Over.mk (𝟙 (Spec (CommRingCat.of k))))).left :=
    inferInstanceAs (IsIso (pullback.fst X.hom (𝟙 _)))
  inferInstanceAs (IsOpenImmersion ((ClassicalLanglands.graphsComplementι fun _ : Unit => x).left ≫
    (fst X (Over.mk (𝟙 _))).left))

/-- `X - x` is the complement of the point `x`. -/
theorem range_inclusion [IsSeparated X.hom] :
    Set.range (inclusion x).left = (Set.range x.left)ᶜ := by
  let p : pullback X.hom (𝟙 (Spec (CommRingCat.of k))) ⟶ X.left := pullback.fst _ _
  have hp : IsIso p := inferInstanceAs (IsIso (pullback.fst X.hom (𝟙 _)))
  have hb : Function.Bijective p := (Scheme.homeoOfIso (asIso p)).bijective
  have hx : ∀ s, p ((pullback.lift x.left (𝟙 (Spec (CommRingCat.of k))) (by simp) :
      Spec (CommRingCat.of k) ⟶ pullback X.hom (𝟙 _)) s) = x.left s := fun s => by
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
  ext y
  constructor
  · rintro ⟨z, rfl⟩ ⟨s, hs⟩
    refine (ClassicalLanglands.mem_graphsComplementOpens _ _).1 z.2 () ⟨s, hb.1 ?_⟩
    exact (hx s).trans hs
  · intro hy
    obtain ⟨w, rfl⟩ := hb.2 y
    refine ⟨⟨w, (ClassicalLanglands.mem_graphsComplementOpens _ _).2 ?_⟩, rfl⟩
    rintro _ ⟨s, rfl⟩
    exact hy ⟨s, (hx s).symm⟩

end

variable (k : Type u) [Field k]

/-- The origin of the affine line. -/
def lineOrigin : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ chartLine k :=
  Over.homMk (Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom (RingHom.id k) fun _ : Fin 1 => (0 : k)))) (by
    refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_id _))
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ a))

/-- The origin of the first chart of the projective line. -/
def origin : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ projectiveLine k :=
  lineOrigin k ≫ chartIncl k 0

/-- The coordinate vanishes at the origin of the line, and nowhere else. -/
theorem mem_range_lineOrigin_iff (v : Spec (.of (MvPolynomial (Fin 1) k))) :
    v ∈ Set.range (lineOrigin k).left ↔ (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ∈ v.asIdeal := by
  let φ : MvPolynomial (Fin 1) k →+* k :=
    MvPolynomial.eval₂Hom (RingHom.id k) fun _ : Fin 1 => (0 : k)
  have hφ : (Spec.map (CommRingCat.ofHom φ) default).asIdeal = RingHom.ker φ :=
    projectiveLine.asIdeal_map_default k φ
  constructor
  · rintro ⟨s, rfl⟩
    obtain rfl : s = (default : Spec (CommRingCat.of k)) :=
      Subsingleton.elim (α := PrimeSpectrum k) _ _
    exact hφ.ge (RingHom.mem_ker.2 (by simp [φ]))
  · intro h0
    have hle : RingHom.ker φ ≤ v.asIdeal := fun p hp => by
      have e : Ideal.Quotient.mk v.asIdeal =
          ((Ideal.Quotient.mk v.asIdeal).comp MvPolynomial.C).comp φ := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
        · simp [φ]
        · rw [Subsingleton.elim i 0, Ideal.Quotient.eq_zero_iff_mem.2 h0]
          simp [φ]
      rw [← Ideal.Quotient.eq_zero_iff_mem, e]
      simp [RingHom.mem_ker.1 hp]
    have hmax : (RingHom.ker φ).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective φ fun a => ⟨MvPolynomial.C a, by simp [φ]⟩
    exact ⟨(default : Spec (CommRingCat.of k)), PrimeSpectrum.ext
      (hφ.trans (hmax.eq_of_le v.isPrime.ne_top hle))⟩

/-- The complement of the origin of the projective line lies in the second chart. -/
theorem exists_comp_chartIncl_one : ∃ j : complement (origin k) ⟶ chartLine k,
    j ≫ chartIncl k 1 = inclusion (origin k) := by
  refine exists_comp_eq (chartIncl k 1) _ ?_
  rw [range_inclusion]
  intro y hy
  obtain ⟨v, rfl⟩ | h := (range_chartIncl_union k).ge (Set.mem_univ y)
  · by_contra hv
    obtain ⟨s, hs⟩ := (mem_range_lineOrigin_iff k v).2
      (not_not.1 fun h => hv ((chart_zero_mem_opensRange_one_iff k v).2 h))
    exact hy ⟨s, congrArg (chartIncl k 0).left hs⟩
  · exact h

/-- The projective line has a rational point other than the origin. -/
theorem nonempty_point_complement : Nonempty (Over.mk (𝟙 _) ⟶ complement (origin k)) := by
  obtain ⟨p, -⟩ := exists_comp_eq (inclusion (origin k)) (lineOrigin k ≫ chartIncl k 1) (by
    rw [range_inclusion]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact (chart_zero_mem_opensRange_one_iff k ((lineOrigin k).left t)).1
      ⟨(lineOrigin k).left s, ht.symm⟩ ((mem_range_lineOrigin_iff k _).1 ⟨t, rfl⟩))
  exact ⟨p⟩

variable {k}

/-- The coordinate of a point of the affine line off the origin is a unit. -/
theorem isUnit_chartCoordinateAt {R : CommAlgCat.{u} k}
    (q : (algSpec (CommRingCat.of k)).obj (op R) ⟶ complement (lineOrigin k)) :
    IsUnit (chartCoordinateAt (q ≫ inclusion (lineOrigin k))) := by
  have : IsSeparated (chartLine k).hom := inferInstanceAs (IsSeparated (Spec.map _))
  obtain ⟨q', hq⟩ := exists_comp_eq (chartIncl k 1)
    ((q ≫ inclusion (lineOrigin k)) ≫ chartIncl k 0) (by
      rintro _ ⟨s, rfl⟩
      refine (chart_zero_mem_opensRange_one_iff k _).2 fun h => ?_
      exact (range_inclusion (lineOrigin k)).le ⟨q.left s, rfl⟩ ((mem_range_lineOrigin_iff k _).2 h))
  exact ProjectiveLine.isUnit_chartCoordinateAt _ q' hq.symm

end ComplementaryLemmas.SpectralHecke

end
