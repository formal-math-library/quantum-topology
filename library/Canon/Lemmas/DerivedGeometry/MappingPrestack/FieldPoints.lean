import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverDescent
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Primes of the components are seen by fields

Every prime of the components of an animated algebra is the only one seen by some arrow to a
discrete field: the unit to the components followed by a map to the residue field.  So a family
of Zariski opens covers as soon as it contains the points with values in fields.

## Main results

* `DerivedGeometry.exists_edge_field`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map of nerves that is the nerve of a functor maps arrows by it. -/
theorem homEquiv_map_eq_nerveMap {C : Type (u + 1)} [Category.{u} C]
    {G : nerve C ⟶ nerve C} {Φ : C ⥤ C} (hG : G = nerveMap Φ) {x y : (nerve C) _⦋0⦌}
    (e : SSet.Edge x y) (hx : nerveEquiv (G.app _ x) = Φ.obj (nerveEquiv x))
    (hy : nerveEquiv (G.app _ y) = Φ.obj (nerveEquiv y)) :
    nerve.homEquiv (e.map G) = eqToHom hx ≫ Φ.map (nerve.homEquiv e) ≫ eqToHom hy.symm := by
  subst hG
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  simp [nerve.homEquiv_edgeMk]
  rfl

/-- A composite that starts with `w ≫ e ≫ n` and goes on with its inverse. -/
theorem eq_of_comp_inv {C : Type*} [Category* C] {X U A R K B Y : C} (w : X ⟶ U) (e : U ⟶ A)
    (n : A ⟶ R) (h : IsIso (w ≫ e ≫ n)) (r : X ⟶ K) (n' : K ⟶ B) (e' : B ⟶ Y) {φ : X ⟶ Y}
    {v : U ⟶ Y} {m : A ⟶ B} (hc : w ≫ v = φ) (hv : v = e ≫ m ≫ e')
    (hm : m = n ≫ (inv (w ≫ e ≫ n) ≫ r) ≫ n') : φ = r ≫ n' ≫ e' := by
  subst hc hv hm
  simpa only [Category.assoc] using IsIso.hom_inv_id_assoc (w ≫ e ≫ n) (r ≫ n' ≫ e')

/-- Every prime of the algebra of a point is the one seen by an arrow to a field, if algebras
give points and every point has an arrow to that of its algebra. -/
theorem exists_edge_field_of_unit {X : SSet.{u + 1}} [Quasicategory X]
    (P : X ⟶ nerve (CommAlgCat.{u} k)) (O : nerve (CommAlgCat.{u} k) ⟶ X)
    {Φ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} (η : Φ ≅ 𝟭 _) (hΦ : O ≫ P = nerveMap Φ)
    {s : X _⦋0⦌} (u : SSet.Edge s (O.app _ (P.app _ s))) (hu : IsIso (nerve.homEquiv (u.map P)))
    (q : PrimeSpectrum (pointRing P (𝟙 X) s)) :
    ∃ (t : X _⦋0⦌) (e : SSet.Edge s t), IsField (pointRing P (𝟙 X) t) ∧ seenPrimes P e ⊆ {q} := by
  have := SSet.quasicategory₂_truncation (E := X)
  let R : CommAlgCat.{u} k := pointRing P (𝟙 X) s
  let x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := P.app _ s
  have hobj (z : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
      nerveEquiv (P.app _ (O.app _ z)) = Φ.obj (nerveEquiv z) := by
    change nerveEquiv ((O ≫ P).app _ z) = _
    rw [hΦ]; rfl
  let a : R ⟶ R := nerve.homEquiv (u.map P) ≫ eqToHom (hobj x) ≫ η.hom.app R
  have : IsIso a := @IsIso.comp_isIso _ _ _ _ _ _ _ hu
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (eqToIso (hobj x)).isIso_hom (η.app R).isIso_hom)
  let K : CommAlgCat.{u} k := CommAlgCat.of k q.asIdeal.ResidueField
  let y : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm K
  let res : R ⟶ K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R q.asIdeal.ResidueField)
  let ρ : R ⟶ K := inv a ≫ res
  let e : SSet.Edge x y := (nerve.homEquiv (x := x) (y := y)).symm ρ
  let v : SSet.Edge (O.app _ x) (O.app _ y) := e.map O
  obtain ⟨⟨w, c⟩⟩ := Truncated.Quasicategory₂.fill21 u.toTruncated v.toTruncated
  have hc := nerve.homEquiv_comp ((SSet.Edge.CompStruct.ofTruncated c).map P)
  let φ := edgeMap P (SSet.Edge.ofTruncated w)
  have hv : nerve.homEquiv (v.map P) = eqToHom (hobj x) ≫ Φ.map ρ ≫ eqToHom (hobj y).symm :=
    (homEquiv_map_eq_nerveMap hΦ e (hobj x) (hobj y)).trans
      (congrArg (fun g ↦ eqToHom (hobj x) ≫ Φ.map g ≫ eqToHom (hobj y).symm)
        (Equiv.apply_symm_apply _ ρ))
  have hφ : φ = res ≫ η.inv.app K ≫ eqToHom (hobj y).symm :=
    eq_of_comp_inv (nerve.homEquiv (u.map P)) (eqToHom (hobj x)) (η.hom.app R) ‹IsIso a› res
      (η.inv.app K) (eqToHom (hobj y).symm) hc hv (NatIso.naturality_2 η ρ).symm
  refine ⟨_, SSet.Edge.ofTruncated w, ?_, ?_⟩
  · exact (CommAlgCat.algEquivOfIso ((eqToIso (hobj y) ≪≫ η.app K))).toRingEquiv.toMulEquiv.isField
      (Field.toIsField q.asIdeal.ResidueField)
  · rintro _ ⟨p, rfl⟩
    let π' := (η.inv.app K ≫ eqToHom (hobj y).symm).hom.toRingHom
    refine PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)
    change φ.hom x ∈ p.asIdeal ↔ x ∈ q.asIdeal
    rw [hφ]
    change π' (algebraMap R q.asIdeal.ResidueField x) ∈ p.asIdeal ↔ _
    rw [← q.asIdeal.algebraMap_residueField_eq_zero]
    refine ⟨fun hx ↦ by_contra fun h ↦ p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      ((Ne.isUnit h).map π')), fun hx ↦ ?_⟩
    rw [hx, map_zero]
    exact zero_mem _

/-- Every prime of `π₀` of an animated algebra is the one seen by an arrow to a field. -/
theorem exists_edge_field (s : (animatedAlgebras k) _⦋0⦌)
    (q : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s)) :
    ∃ (t : (animatedAlgebras k) _⦋0⦌) (e : SSet.Edge s t),
      IsField (pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) t) ∧
        seenPrimes (animatedAlgebras.piZero k) e ⊆ {q} := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  obtain ⟨Φ, ⟨η⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  exact exists_edge_field_of_unit _ _ η hΦ
    (MapEdge.component (D := animatedAlgebras k) adj.unit adj.ι₀_unit adj.ι₁_unit s)
    (isIso_homEquiv_of_edge_eq (by rfl) (animatedAlgebras.isIso_piZero_unit adj s)) q

end DerivedGeometry
