import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.Circle
import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.Universe.Sanity
import Canon.Lemmas.ComplementaryLemmas.ShiftedSpectrum.Zero

/-!
# Tests for the geometric fixed points with an action of the circle
-/

noncomputable section

namespace ComplementaryLemmas.CircleFixedPointsSanity

universe u v w

open CategoryTheory OrthogonalSpectrum CoordinateFree GeometricFixedPointsSanity
open UniverseFixedPointsSanity

section Central

variable {G : Type v} [CommGroup G] {K : Type w} [CommGroup K] (ι : G →* K)
  (X : GSpectrum.{u} G)

/-- The action of an element of a commutative group on a spectrum with an action of the group, as a
map of such spectra. -/
def centralAction (z : G) : X ⟶ X where
  hom := X.ρ z
  comm g := (map_mul X.ρ z g).symm.trans
    ((congrArg X.ρ (mul_comm z g)).trans (map_mul X.ρ g z))

/-- A point of `X(ℝⁿ ⊕ V)` fixed by `z`, which acts on `X` and `V`: its image under the action of
`z` on `X` is that under the action of `z⁻¹` on `V`. -/
theorem shiftedHom_centralAction (V : Action EuclideanSpaceCat.{u} K) (z : G)
    {n : ℕ} {x : (shiftedSpectrum V.V X.V).X n}
    (hx : (((diagonalAction ι).obj (((actionBifunctor spectrumShift).obj V).obj X)).V.ρ z).f n x =
      x) :
    (shiftedHom V.V (X.ρ z)).f n x = (shiftedMap X.V (V.ρ (ι z)⁻¹)).f n
      ((shiftedHom V.V (X.ρ 1)).f n x) := by
  have h₁ : (shiftedHom V.V (X.ρ 1)).f n x = x :=
    (congrArg (fun f => (shiftedHom V.V f).f n x) (map_one X.ρ)).trans
      (congrArg (fun f => MatrixGroupSpectrum.Hom.f f n x) (shiftedHom_id X.V))
  have h₂ (y : (shiftedSpectrum V.V X.V).X n) : (shiftedMap X.V (V.ρ (ι z)⁻¹)).f n
      ((shiftedMap X.V (V.ρ (ι z))).f n y) = y :=
    (congrArg (fun f => MatrixGroupSpectrum.Hom.f f n y)
      (shiftedMap_comp X.V (V.ρ (ι z)) (V.ρ (ι z)⁻¹))).symm.trans <|
    (congrArg (fun φ => (shiftedMap X.V φ).f n y) ((map_mul V.ρ _ _).symm.trans
      ((congrArg V.ρ (inv_mul_cancel _)).trans (map_one V.ρ)))).trans
    (congrArg (fun f => MatrixGroupSpectrum.Hom.f f n y) (shiftedMap_id X.V))
  rw [h₁]
  exact (h₂ _).symm.trans (congrArg _ hx)

theorem hocolimShift_map_centralAction {J : Type u} [SmallCategory J]
    (V : J ⥤ Action EuclideanSpaceCat.{u} K) (z : G) :
    ((hocolimShift ι (fixedPoints ⊤) V).map (centralAction X z)).hom =
      ((hocolimShift ι (fixedPoints ⊤) V).obj X).ρ (ι z)⁻¹ :=
  spectrumHocolim.hom_ext fun _ _ c t x => congrArg (spectrumHocolim.mk
    (D := (V ⋙ shiftedValue ι (fixedPoints ⊤)).flip.obj X ⋙ Action.forget _ _) c t) <|
    Subtype.ext <|
    shiftedHom_centralAction ι X _ z (x.2 z (Subgroup.mem_top z))

end Central

section Free

variable {G : Type u} [CommGroup G] {K : Type w} [CommGroup K] (ι : G →* K) {J : Type u}
  [SmallCategory J] (V : J ⥤ Action EuclideanSpaceCat.{u} K)

/-- The fixed points of the shifts of a spectrum with free orbits vanish, and so does their homotopy
colimit. -/
theorem subsingleton_hocolimShift_free [Nontrivial G] (n : ℕ) :
    Subsingleton (((hocolimShift ι (fixedPoints ⊤) V).obj (optionGSpectrum G)).V.X n) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let D := (V ⋙ shiftedValue ι (fixedPoints ⊤)).flip.obj (optionGSpectrum G) ⋙ Action.forget _ K
  have hbase (j : J) (x : (D.obj j).X n) : x = (D.obj j).base n := by
    refine Subtype.ext (eq_base_of_label ?_)
    have h := congrArg (label _) (x.2 g (Subgroup.mem_top g))
    have h' := (label_hom g _).symm.trans ((label_map _ _).symm.trans h)
    cases e : label _ x.1 with
    | none => rfl
    | some a =>
      rw [e] at h'
      exact (hg (mul_eq_right.1 (Option.some_injective _ h'))).elim
  have (z : ((hocolimShift ι (fixedPoints ⊤) V).obj (optionGSpectrum G)).V.X n) :
      z = ((hocolimShift ι (fixedPoints ⊤) V).obj (optionGSpectrum G)).V.base n := by
    induction z using spectrumHocolim.ind with
    | h₀ => rfl
    | h k c t x => exact (congrArg _ (hbase _ x)).trans (spectrumHocolim.mk_base (D := D) c t)
  exact ⟨fun z z' => (this z).trans (this z').symm⟩

theorem zeroShift_injective (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Subsingleton V] (Y : OrthogonalSpectrum.{u}) (n : ℕ) :
    Function.Injective ((zeroShift V Y).f n) :=
  have := isIso_zeroShift (V := V) Y
  injective_of_isIso _ n

/-- The homotopy colimit of the fixed points of the shifts holds the points of a spectrum with
trivial action, if `0` is among the representations and only its identity leads to it. -/
theorem nontrivial_hocolimShift_trivial {j : J} [Subsingleton (V.obj j).V]
    (hj : ∀ i (a : i ⟶ j), ∃ h : i = j, a = eqToHom h) (n : ℕ) : Nontrivial
      (((hocolimShift ι (fixedPoints ⊤) V).obj (Action.trivial G (optionSpectrum G))).V.X n) := by
  let X := Action.trivial G (optionSpectrum G)
  let D := (V ⋙ shiftedValue ι (fixedPoints ⊤)).flip.obj X ⋙ Action.forget _ K
  have h (g : G) (x : Option G) : (shiftedMap X.V ((V.obj j).ρ (ι g))).f n
      ((shiftedHom (V.obj j).V (X.ρ g)).f n ((zeroShift (V.obj j).V X.V).f n x)) =
        (zeroShift (V.obj j).V X.V).f n x :=
    (congrArg ((shiftedMap X.V ((V.obj j).ρ (ι g))).f n) (congrArg (fun f =>
      MatrixGroupSpectrum.Hom.f f n ((zeroShift (V.obj j).V X.V).f n x)) (shiftedHom_id X.V))).trans
        (congrArg (fun f : X.V ⟶ shiftedSpectrum (V.obj j).V X.V => f.f n x)
          (zeroShift_map X.V ((V.obj j).ρ (ι g))))
  let a (x : Option G) : (D.obj j).X n := ⟨(zeroShift (V.obj j).V X.V).f n x, fun g _ => h g x⟩
  have ha : Function.Injective a := fun x y e =>
    zeroShift_injective (V.obj j).V X.V n (congrArg Subtype.val e)
  exact ((spectrumHocolim.inclusion_injective_of_forall_eq (D := D) hj n).comp ha).nontrivial

end Free

/-- Only the identity leads to the family without members. -/
theorem eq_emptyFamily {P : Type u} [Preorder P] (V : PosetFamily P) (a : V ⟶ emptyFamily P) :
    ∃ h : V = emptyFamily P, a = eqToHom h := by
  obtain ⟨n, V⟩ := V
  have e : Fin n ↪ Fin 0 := PosetFamily.Hom.toEmbedding a
  obtain rfl : n = 0 := Nat.le_zero.1 (by simpa using Fintype.card_le_of_embedding e)
  obtain rfl : V = Fin.elim0 := Subsingleton.elim _ _
  exact ⟨rfl, Subtype.ext (ULift.ext _ _ (DFunLike.ext _ _ fun i => i.elim0))⟩

section Circle

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse Circle U)
  (p : ℕ) [Fact p.Prime]

/-- The roots of unity act on the geometric fixed points through the circle as the inverses of the
maps that they induce through `X`. -/
theorem cyclicGeometricFixedPoints_map_centralAction (X : GSpectrum.{u} (pruferLevel p 1))
    (z : pruferLevel p 1) :
    ((cyclicGeometricFixedPoints 𝒰 p).map (centralAction X z)).hom.hom =
      ((cyclicGeometricFixedPoints 𝒰 p).obj X).obj.ρ (cyclicToCircle p z)⁻¹ :=
  hocolimShift_map_centralAction _ X _ z

/-- The same for the lax form. -/
theorem laxGeometricFixedPoints_map_centralAction (X : GSpectrum.{u} (pruferLevel p 1))
    (z : pruferLevel p 1) :
    ((laxGeometricFixedPoints 𝒰 p).map (centralAction X z)).hom.hom =
      ((laxGeometricFixedPoints 𝒰 p).obj X).obj.ρ (cyclicToCircle p z)⁻¹ :=
  hocolimShift_map_centralAction _ X _ z

end Circle

instance (p : ℕ) [Fact p.Prime] : Nontrivial (pruferLevel p 1) := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (Fact.out : p.Prime).ne_zero⟩
  refine Finite.one_lt_card_iff_nontrivial.1 ?_
  rw [Complex.card_rootsOfUnity, pow_one]
  exact (Fact.out : p.Prime).one_lt

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse Circle U)
  (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- The geometric fixed points of a spectrum with free orbits vanish. -/
theorem subsingleton_cyclicGeometricFixedPoints_free : Subsingleton
    (((cyclicGeometricFixedPoints 𝒰 p).obj (optionGSpectrum (pruferLevel p 1))).obj.V.X n) :=
  subsingleton_hocolimShift_free _ _ n

/-- The lax form of the geometric fixed points of a spectrum with free orbits vanishes. -/
theorem subsingleton_laxGeometricFixedPoints_free : Subsingleton
    (((laxGeometricFixedPoints 𝒰 p).obj (optionGSpectrum (pruferLevel p 1))).obj.V.X n) :=
  subsingleton_hocolimShift_free _ _ n

/-- The geometric fixed points of a spectrum with trivial action and a point besides the base point
do not vanish. -/
theorem nontrivial_cyclicGeometricFixedPoints_trivial : Nontrivial (((cyclicGeometricFixedPoints
    𝒰 p).obj (Action.trivial (pruferLevel p 1) (optionSpectrum (pruferLevel p 1)))).obj.V.X n) :=
  nontrivial_hocolimShift_trivial _ _ (j := zeroPart 𝒰 (cyclicToCircle p).range)
    (fun _ a => ⟨(isMin_zeroPart 𝒰 _).eq_of_le (leOfHom a), Subsingleton.elim _ _⟩) n

/-- Nor does their lax form. -/
theorem nontrivial_laxGeometricFixedPoints_trivial : Nontrivial (((laxGeometricFixedPoints
    𝒰 p).obj (Action.trivial (pruferLevel p 1) (optionSpectrum (pruferLevel p 1)))).obj.V.X n) :=
  nontrivial_hocolimShift_trivial _ _ (j := emptyFamily _) eq_emptyFamily n

end ComplementaryLemmas.CircleFixedPointsSanity

end
