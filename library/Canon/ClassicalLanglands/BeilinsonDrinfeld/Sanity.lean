/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.ClassicalLanglands.TrivialisedTorsor.Sanity
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.BeauvilleLaszlo
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Factor
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OpenBaseChange
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PowerTwists
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel

/-!
# Tests for Beilinson–Drinfeld Grassmannians

Points of powers are tuples and diagonals repeat coordinates.  The complement of the graphs is
everything for the empty set, so that `Gr_∅` is the base.  The unit is a section of the projection,
and the diagonals are base changes along the diagonals of the powers.  Over coordinates with
disjoint graphs the Grassmannians factorise, and over a rational point of a curve the fibre is the
affine Grassmannian.  For `X = 𝔸¹` and `G = 𝔾_m` over `ℚ` the points over the origin are given by
the powers of the coordinate, which is invertible away from it.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace AlgebraicGeometry.BeilinsonDrinfeldTests

open BeilinsonDrinfeld

section General

variable {k : CommRingCat.{u}} {X : Over (Spec k)} {I J : Type u} [Finite I] [Finite J]
  {T : Over (Spec k)}

/-- A point of the power is the tuple of its coordinates. -/
def coordEquiv : (T ⟶ power X I) ≃ (I → (T ⟶ X)) where
  toFun := coord
  invFun := tuple
  left_inv _ := power_hom_ext fun _ => coord_tuple _ _
  right_inv _ := funext (coord_tuple _)

/-- The diagonal of a pair of repeated coordinates sends `y` to `(y, y)`. -/
theorem powerMap_diagonal (y : T ⟶ X) :
    tuple (fun _ : PUnit.{u + 1} => y) ≫ powerMap X (fun _ : ULift.{u} Bool => PUnit.unit) =
      tuple fun _ => y :=
  power_hom_ext fun j => by rw [coord_comp_powerMap, coord_tuple, coord_tuple]

/-- The identity map gives the identity of the power. -/
theorem powerMap_id : powerMap X (id : I → I) = 𝟙 _ :=
  power_hom_ext fun _ => by simp [powerMap]

/-- The flip of two factors exchanges the two coordinates. -/
theorem powerMap_flip (y z : T ⟶ X) :
    tuple (fun b : ULift.{u} Bool => if b.down then y else z) ≫
        powerMap X (fun b : ULift.{u} Bool => ULift.up (!b.down)) =
      tuple fun b : ULift.{u} Bool => if b.down then z else y :=
  power_hom_ext fun j => by
    rw [coord_comp_powerMap, coord_tuple, coord_tuple]
    rcases j with ⟨_ | _⟩ <;> simp

/-- The diagonals of the powers compose as the surjections do. -/
theorem powerMap_functorial {K : Type u} [Finite K] (φ : J → I) (ψ : K → J) (x : T ⟶ power X I)
    (l : K) : coord ((x ≫ powerMap X φ) ≫ powerMap X ψ) l = coord x (φ (ψ l)) := by
  rw [coord_comp_powerMap, coord_comp_powerMap]

/-- For the map of `{0, 1, 2}` onto `{0, 1}` that takes `0` and `1` to `0` the diagonal sends
`(y, z)` to `(y, y, z)`. -/
theorem powerMap_three (y z : T ⟶ X) :
    tuple (fun b : ULift.{u} (Fin 2) => ![y, z] b.down) ≫
        powerMap X (fun i : ULift.{u} (Fin 3) => ULift.up (![0, 0, 1] i.down)) =
      tuple fun i : ULift.{u} (Fin 3) => ![y, y, z] i.down :=
  power_hom_ext fun ⟨i⟩ => by
    rw [coord_comp_powerMap, coord_tuple, coord_tuple]
    fin_cases i <;> rfl

variable [IsSeparated X.hom]

/-- The diagonal of a surjection is a closed immersion. -/
theorem isClosedImmersion_powerMap {φ : J → I} (hφ : Function.Surjective φ) :
    IsClosedImmersion (powerMap X φ).left := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have e : powerMap X φ ≫ powerMap X s = 𝟙 _ := power_hom_ext fun i => by
    rw [coord_comp_powerMap, powerMap, coord_tuple, hs i]
  have := property_power_hom (X := X) @IsSeparated inferInstance I
  have := property_power_hom (X := X) @IsSeparated inferInstance J
  have : IsSeparated ((powerMap X s).left ≫ (power X I).hom) :=
    (Over.w (powerMap X s)).symm ▸ inferInstance
  have : IsSeparated (powerMap X s).left := IsSeparated.of_comp _ (power X I).hom
  have : IsClosedImmersion ((powerMap X φ).left ≫ (powerMap X s).left) := by
    rw [← Over.comp_left, e]
    exact inferInstanceAs (IsClosedImmersion (𝟙 _))
  exact IsClosedImmersion.of_comp (powerMap X φ).left (powerMap X s).left

/-- Without coordinates nothing is removed. -/
theorem offGraphs_eq_top [IsEmpty I] (x : T ⟶ power X I) : offGraphs x = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_offGraphs.2 fun i => isEmptyElim i

/-- Every graph is removed. -/
theorem graph_not_mem_offGraphs (x : T ⟶ power X I) (i : I) (t : T.left) :
    (graph (coord x i)).left t ∉ offGraphs x :=
  fun h => mem_offGraphs.1 h i ⟨t, rfl⟩

variable {G : Over (Spec k)} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- A torsor trivialised on the whole is trivial with its trivialisation. -/
theorem class_eq_trivial {Y : Over (Spec k)} {U : Y.left.Opens} (hU : U = ⊤)
    (c : TrivialisedTorsor.Class G (openInclusion U)) :
    c = TrivialisedTorsor.Class.unit G (openInclusion U) := by
  subst hU
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  have : IsIso ((Over.forget _).map (openInclusion (⊤ : Y.left.Opens))) :=
    (Scheme.topIso Y.left).isIso_hom
  have : IsIso (openInclusion (⊤ : Y.left.Opens)) := isIso_of_reflects_iso _ (Over.forget _)
  exact a.toClass_eq_trivial (inv (openInclusion ⊤) ≫ a.triv)
    (by rw [Category.assoc, a.triv_proj, IsIso.inv_hom_id]) (IsIso.hom_inv_id_assoc _ _)

/-- `Gr_∅` is the base: every point is the unit. -/
theorem eq_unit_of_isEmpty [IsEmpty I] (R : CommAlgCat.{u} k)
    (a : (grassmannian X G I).obj R) : a = (unit X G I).app R ⟨a.x⟩ :=
  congrArg (Point.mk a.x) (class_eq_trivial (offGraphs_eq_top a.x) a.cls)

/-- The unit is a section of the projection. -/
theorem unit_proj : unit X G I ≫ proj X G I = 𝟙 _ :=
  rfl

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The diagonals of the Grassmannians lie over those of the powers. -/
theorem diagonal_proj {φ : J → I} (hφ : Function.Surjective φ) :
    diagonal X G I hφ ≫ proj X G J = proj X G I ≫
      Functor.whiskerRight ((Scheme.schemePoints k).map (powerMap X φ)) uliftFunctor :=
  rfl

/-- The diagonals send units to units. -/
theorem unit_diagonal {φ : J → I} (hφ : Function.Surjective φ) (R : CommAlgCat.{u} k)
    (x : ((algSpec k).rightOp.obj R).unop ⟶ power X I) :
    (diagonal X G I hφ).app R ((unit X G I).app R ⟨x⟩) =
      (unit X G J).app R ⟨x ≫ powerMap X φ⟩ :=
  congrArg (Point.mk _) (TrivialisedTorsor.Class.pullbackOpen_trivial _ _)

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- `Gr_I` is the base change of `Gr_J` along the diagonal of the powers: over a point `x` of
`X^I` the points of both are in bijection. -/
theorem diagonal_bijective {φ : J → I} (hφ : Function.Surjective φ)
    (x : T ⟶ power X I) :
    Function.Bijective fun a : {a : Point X G I T // a.x = x} =>
      (⟨a.1.repeatCoordinates hφ, congrArg (· ≫ powerMap X φ) a.2⟩ :
        {b : Point X G J T // b.x = x ≫ powerMap X φ}) := by
  constructor
  · rintro ⟨⟨z, c⟩, hz⟩ ⟨⟨y, d⟩, hy⟩ h
    obtain rfl : z = x := hz
    obtain rfl : y = z := hy
    refine Subtype.ext (congrArg (Point.mk _) ?_)
    have h0 : (⟨y, c⟩ : Point X G I T).repeatCoordinates hφ =
        (⟨y, d⟩ : Point X G I T).repeatCoordinates hφ := congrArg Subtype.val h
    have h1 : c.pullbackOpen (𝟙 _) (offGraphs_powerMap_le hφ y) =
        d.pullbackOpen (𝟙 _) (offGraphs_powerMap_le hφ y) := by
      injection h0
    have h2 := congrArg (fun e => TrivialisedTorsor.Class.pullbackOpen e (𝟙 _)
      (offGraphs_le_powerMap φ _)) h1
    have hback (e : TrivialisedTorsor.Class G (openInclusion (offGraphs y))) :
        (e.pullbackOpen (𝟙 _) (offGraphs_powerMap_le hφ y)).pullbackOpen (𝟙 _)
          (offGraphs_le_powerMap φ y) = e :=
      (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans
        ((TrivialisedTorsor.Class.pullbackOpen_congr _ (Category.comp_id _) _).trans
          (TrivialisedTorsor.Class.pullbackOpen_id _ _))
    exact (hback c).symm.trans (h2.trans (hback d))
  · rintro ⟨⟨y, d⟩, hy⟩
    obtain rfl : y = x ≫ powerMap X φ := hy
    refine ⟨⟨⟨x, d.pullbackOpen (𝟙 _) (offGraphs_le_powerMap φ x)⟩, rfl⟩, Subtype.ext ?_⟩
    refine congrArg (Point.mk _) ((TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans
      ((TrivialisedTorsor.Class.pullbackOpen_congr d (Category.comp_id _) _).trans
        (TrivialisedTorsor.Class.pullbackOpen_id _ _)))

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The diagonals of the Grassmannians compose as the surjections do. -/
theorem diagonal_comp {K : Type u} [Finite K] {φ : J → I} {ψ : K → J} (hφ : Function.Surjective φ)
    (hψ : Function.Surjective ψ) :
    diagonal X G I hφ ≫ diagonal X G J hψ = diagonal X G I (hφ.comp hψ) := by
  ext R a
  refine Point.ext_of_pullbackOpen
    ((Category.assoc _ _ _).trans (congrArg (a.x ≫ ·) (powerMap_comp φ ψ))) ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  exact TrivialisedTorsor.Class.pullbackOpen_congr _ (by simp) _

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The identity gives the identity diagonal. -/
theorem diagonal_id : diagonal X G I (Function.surjective_id (α := I)) = 𝟙 _ := by
  ext R a
  refine Point.ext_of_pullbackOpen
    ((congrArg (a.x ≫ ·) powerMap_id).trans (Category.comp_id _)) ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  exact (TrivialisedTorsor.Class.pullbackOpen_congr _ (Category.comp_id _) _).trans
    (TrivialisedTorsor.Class.pullbackOpen_id _ le_rfl)

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The fibres of the Grassmannians depend on the set of the coordinates alone: over a tuple with
the same coordinates there is one point with the same torsor and trivialisation. -/
theorem existsUnique_point_of_range_eq (a : Point X G I T) {y : T ⟶ power X J}
    (h : Set.range (coord a.x) = Set.range (coord y)) :
    ∃! b : Point X G J T, b.x = y ∧
      ∃ hb : offGraphs b.x ≤ offGraphs a.x, a.cls.pullbackOpen (𝟙 _) hb = b.cls := by
  have hle : offGraphs y ≤ offGraphs a.x := fun z hz => mem_offGraphs.2 fun i => by
    obtain ⟨j, hj⟩ : coord a.x i ∈ Set.range (coord y) := h ▸ ⟨i, rfl⟩
    exact hj ▸ mem_offGraphs.1 hz j
  refine ⟨⟨y, a.cls.pullbackOpen (𝟙 _) hle⟩, ⟨rfl, hle, rfl⟩, ?_⟩
  rintro ⟨z, d⟩ ⟨hz, _, hd⟩
  obtain rfl : z = y := hz
  exact congrArg (Point.mk _) hd.symm

/-- **Factorisation.** Over blocks of coordinates with disjoint graphs `Gr_J` is the product of
the Grassmannians of the blocks, in exactly one way that keeps the torsor near each block. -/
theorem existsUnique_blocks [Nonempty I] (φ : J → I) (R : CommAlgCat.{u} k) :
    ∃! e : {a : (grassmannian X G J).obj R // IsBlockSeparated φ a.x} ≃
        {b : ∀ i, (grassmannian X G {j // φ j = i}).obj R //
          IsBlockSeparated φ (joinBlocks φ fun i => (b i).x)},
      ∀ a i, IsBlockPart φ i a.1 ((e a).1 i) := by
  obtain ⟨c, hc, -⟩ := BeilinsonDrinfeldGrassmannian.existsUnique_isFactorisation X G φ
  refine ⟨(c.app R).toEquiv, hc R, fun e he => Equiv.ext fun a => Subtype.ext (funext fun i =>
    BeilinsonDrinfeldGrassmannian.eq_of_isBlockPart_of_isBlockPart X G a.2 (he a i) (hc R a i))⟩

omit [Finite I] in
/-- The factorisation takes the unit section to the unit sections of the blocks. -/
theorem isBlockPart_unit_iff {φ : J → I} {R : CommAlgCat.{u} k}
    {x : ((algSpec k).rightOp.obj R).unop ⟶ power X J} (hx : IsBlockSeparated φ x) (i : I)
    (b : (grassmannian X G {j // φ j = i}).obj R) :
    IsBlockPart φ i ((unit X G J).app R ⟨x⟩) b ↔
      b = (unit X G {j // φ j = i}).app R ⟨blockCoords φ x i⟩ := by
  have hp : IsBlockPart φ i ((unit X G J).app R ⟨x⟩)
      ((unit X G {j // φ j = i}).app R ⟨blockCoords φ x i⟩) :=
    BeilinsonDrinfeldGrassmannian.isBlockPart_trivial x i
  exact ⟨fun hb => BeilinsonDrinfeldGrassmannian.eq_of_isBlockPart_of_isBlockPart X G
    (a := (unit X G J).app R ⟨x⟩) hx hb hp, fun hb => hb ▸ hp⟩

omit [Finite I] [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The factorisations commute with the diagonals: repeating coordinates repeats them in the
blocks. -/
theorem isBlockPart_diagonal {K : Type u} [Finite K] {φ : J → I} {ψ : K → J}
    (hψ : Function.Surjective ψ) {R : CommAlgCat.{u} k} {a : (grassmannian X G J).obj R} {i : I}
    {b : (grassmannian X G {j // φ j = i}).obj R} (h : IsBlockPart φ i a b)
    (hψi : Function.Surjective fun l : {l // (φ ∘ ψ) l = i} => (⟨ψ l, l.2⟩ : {j // φ j = i})) :
    IsBlockPart (φ ∘ ψ) i ((diagonal X G J hψ).app R a) ((diagonal X G _ hψi).app R b) :=
  BeilinsonDrinfeldGrassmannian.isBlockPart_repeatCoordinates hψ h hψi

/-- **Open base change.** Each point of the Grassmannian of an open subscheme is the restriction of
exactly one point over its image. -/
theorem existsUnique_restriction {X' : Over (Spec k)} [IsSeparated X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] {R : CommAlgCat.{u} k} (b : (grassmannian X' G I).obj R) :
    ∃! a : (grassmannian X G I).obj R, a.x = tuple (fun i => coord b.x i ≫ j) ∧
      ∃ h : offGraphs b.x ≤ (j ▷ _).left ⁻¹ᵁ offGraphs a.x, a.cls.pullbackOpen (j ▷ _) h = b.cls :=
  BeilinsonDrinfeldGrassmannian.existsUnique_restrict_eq j b

end General

section Curve

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

/-- The constant tuple at a rational point. -/
abbrev constantPoint (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (S : Over (Spec (CommRingCat.of k))) : S ⟶ power X PUnit.{u + 1} :=
  tuple fun _ => (Over.homMk S.hom : S ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≫ x

/-- Off the graph of a constant point means away from the point. -/
theorem offGraphs_constantPoint (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (S : Over (Spec (CommRingCat.of k))) : offGraphs (constantPoint x S) = punctureAt x S := by
  let p : S ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk S.hom
  have hp {W : Over (Spec (CommRingCat.of k))} (v w : W ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))) :
      v = w := Over.OverMorphism.ext ((Category.comp_id _).symm.trans
        ((Over.w v).trans ((Over.w w).symm.trans (Category.comp_id _))))
  have hpb : IsPullback (graph (p ≫ x)) p (fst X S) x :=
    ⟨⟨lift_fst _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd X S) (fun s => by
      apply CartesianMonoidalCategory.hom_ext
      · rw [graph, Category.assoc, Category.assoc, lift_fst, s.condition, ← Category.assoc,
          ← Category.assoc]
        exact congrArg (· ≫ x) (hp _ _)
      · rw [graph, Category.assoc, Category.assoc, lift_snd, Category.comp_id])
      (fun s => hp _ _) fun s m h _ => by
        rw [← h, Category.assoc, graph, lift_snd, Category.comp_id]⟩⟩
  have hx : Set.range x.left = {ratPointImage x} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨_, rfl⟩, fun _ ⟨q, hq⟩ =>
      hq.symm.trans (congrArg x.left (@Subsingleton.elim (PrimeSpectrum k) _ q _))⟩
  ext z
  rw [SetLike.mem_coe, mem_offGraphs]
  constructor
  · rintro h (hz : (fst X S).left z = ratPointImage x)
    obtain ⟨r, hr⟩ : (fst X S).left z ∈ Set.range x.left := hx ▸ hz
    obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback (hpb.map (Over.forget _)) z r hr.symm
    refine h PUnit.unit ⟨q, ?_⟩
    rw [coord_tuple]
    exact hq
  · rintro h i ⟨t, rfl⟩
    rw [coord_tuple] at h
    refine h (show _ = _ from ?_)
    have h1 : (fst X S).left ((graph (p ≫ x)).left t) = x.left (p.left t) :=
      congrArg (fun f : S ⟶ X => f.left t) hpb.w
    exact h1.trans (hx.le ⟨p.left t, rfl⟩)

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)}

/-- The restriction of a point of the Grassmannian to the disc at `x` is the given torsor on the
disc with the given trivialisation on the punctured disc. -/
def RestrictsTo (ht : IsUniformizerAt x t) {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {R : CommAlgCat.{u} k} (a : (grassmannian X G PUnit.{u + 1}).obj R)
    (d : (torsorGrassmannian G).obj R) : Prop :=
  ∃ (g : puncturedDiscOver k R ⟶ Over.mk ((offGraphs a.x).ι ≫ (X ⊗ _).hom))
    (w : g ≫ openInclusion (offGraphs a.x) = puncturedDiscInclusion k R ≫ discMapOver ht R),
    a.cls.pullback (discMapOver ht R) g w = d

/-- The affine group scheme of a Hopf algebra. -/
abbrev groupOf (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] :
    Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))

/-- **The fibre over a rational point of a curve is the affine Grassmannian.** For a connected
reductive group a torsor on the disc at `x` trivialised on the punctured disc is the restriction of
exactly one point over `x`. -/
theorem existsUnique_point_of_disc [IsAlgClosed k] [CharZero k] [LocallyOfFiniteType X.hom]
    (ht : IsUniformizerAt x t) {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) (R : CommAlgCat.{u} k)
    (d : (torsorGrassmannian (groupOf k H)).obj R) :
    ∃! a : (grassmannian X (groupOf k H) PUnit.{u + 1}).obj R,
      (proj X (groupOf k H) PUnit.{u + 1}).app R a = ⟨constantPoint x _⟩ ∧ RestrictsTo ht a d := by
  obtain ⟨M⟩ := hG.nonempty_matrixModel
  obtain ⟨c, hc, hu⟩ := (ht.restrictToDisc_bijective M R).existsUnique d
  have key : ∀ V, V = punctureAt x (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))) →
      ∃! c : TrivialisedTorsor.Class (groupOf k H) (openInclusion V),
        ∃ g w, c.pullback (discMapOver ht R) g w = d := by
    rintro _ rfl
    refine ⟨c, ⟨puncturedDiscMapOver R ht, puncturedDiscMapOver_comp ht R, hc⟩, ?_⟩
    rintro c' ⟨g, w, h⟩
    obtain rfl : g = puncturedDiscMapOver R ht :=
      hom_ext_openInclusion (w.trans (puncturedDiscMapOver_comp ht R).symm)
    exact hu c' h
  obtain ⟨c', hc', hu'⟩ := key _ (offGraphs_constantPoint x _)
  refine ⟨⟨_, c'⟩, ⟨rfl, hc'⟩, ?_⟩
  rintro ⟨z, e⟩ ⟨hz, he⟩
  obtain rfl : z = constantPoint x _ := congrArg ULift.down hz
  exact congrArg (Point.mk _) (hu' e he)

end Curve

section AffineLine

/-- The ground field. -/
abbrev ground : CommRingCat := CommRingCat.of ℚ

/-- The affine line over `ℚ`. -/
abbrev line : Over (Spec ground) :=
  (algSpec ground).obj (op (CommAlgCat.of ℚ (Polynomial ℚ)))

/-- The test scheme `Spec ℚ`. -/
abbrev point : Over (Spec ground) :=
  (algSpec ground).obj (op (CommAlgCat.of ℚ ℚ))

instance : IsSeparated line.hom :=
  inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))))

/-- The multiplicative group over `ℚ`. -/
abbrev gm : Over (Spec ground) :=
  (Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec ground)

instance : LocallyOfFinitePresentation gm.hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2
      (Algebra.FinitePresentation.of_finiteType.1 inferInstance))

/-- The trivial torsor, trivialised by the function `g` off the graphs of `x`. -/
abbrev twist {I : Type} [Finite I] (x : point ⟶ power line I)
    (g : Over.mk ((offGraphs x).ι ≫ (line ⊗ point).hom) ⟶ gm) : Point line gm I point :=
  ⟨x, TrivialisedTorsor.toClass
    ⟨SchemeTorsor.trivial gm _, lift (openInclusion (offGraphs x)) g, lift_fst _ _⟩⟩

/-- The origin of the line. -/
def origin : point ⟶ line :=
  (algSpec ground).map (CommAlgCat.ofHom (Polynomial.aeval (R := ℚ) (0 : ℚ))).op

/-- The origin, as a point of the power with one factor. -/
abbrev originTuple : point ⟶ power line PUnit :=
  tuple fun _ => origin

instance : IsIso point.hom := by
  change IsIso (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)))
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  infer_instance

instance (A : Over (Spec ground)) : Subsingleton (A ⟶ point) :=
  ⟨fun a b => Over.OverMorphism.ext ((cancel_mono point.hom).1 ((Over.w a).trans (Over.w b).symm))⟩

/-- The point `(y, *)` over a point `y` of the line. -/
def lineSection : line ⟶ line ⊗ point :=
  lift (𝟙 _) (Over.homMk (line.hom ≫ inv point.hom)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
      (Category.comp_id _))))

/-- The line is the product of the line with the point. -/
theorem fst_lineSection : fst line point ≫ lineSection = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp [lineSection]) (Subsingleton.elim _ _)

/-- The inclusion of `𝔾_m` in the line. -/
def puncture : gm ⟶ line :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ)))) (by
    exact (Spec.map_comp (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))
      (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ)))).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _))))

instance : IsOpenImmersion puncture.left :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial ℚ)

/-- The inclusion misses exactly the origin. -/
theorem mem_range_puncture {p : line.left} :
    p ∈ Set.range puncture.left ↔ p ∉ Set.range origin.left := by
  change p ∈ Set.range (PrimeSpectrum.comap (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ))) ↔
    p ∉ Set.range (PrimeSpectrum.comap (Polynomial.aeval (R := ℚ) (0 : ℚ)).toRingHom)
  rw [PrimeSpectrum.localization_away_comap_range _ (Polynomial.X : Polynomial ℚ)]
  constructor
  · rintro hp ⟨q, rfl⟩
    exact hp (show Polynomial.aeval (0 : ℚ) Polynomial.X ∈ q.asIdeal by simp)
  · intro hp hX
    refine hp ⟨⊥, PrimeSpectrum.ext ?_⟩
    change Ideal.comap _ ⊥ = _
    have hker : RingHom.ker (Polynomial.aeval (R := ℚ) (0 : ℚ)).toRingHom =
        Ideal.span {Polynomial.X} := by
      ext f
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, RingHom.mem_ker,
        Polynomial.coeff_zero_eq_eval_zero]
      simp [Polynomial.eval]
    have hmax : (RingHom.ker (Polynomial.aeval (R := ℚ) (0 : ℚ)).toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun r => ⟨Polynomial.C r, by simp⟩
    exact hmax.eq_of_le p.isPrime.ne_top (hker ▸ (Ideal.span_singleton_le_iff_mem _).2 hX)

/-- Off the graph of the origin means off the origin. -/
theorem mem_offGraphs_origin {z : (line ⊗ point).left} :
    z ∈ offGraphs originTuple ↔ (fst line point).left z ∈ Set.range puncture.left := by
  have hg : graph origin = origin ≫ lineSection :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [graph, lineSection]) (Subsingleton.elim _ _)
  rw [mem_offGraphs, mem_range_puncture]
  constructor
  · rintro h ⟨t, ht⟩
    refine h PUnit.unit ⟨t, ?_⟩
    rw [coord_tuple, hg]
    refine (congrArg lineSection.left ht).trans ?_
    exact congrArg (fun f : line ⊗ point ⟶ line ⊗ point => f.left z) fst_lineSection
  · rintro h i ⟨t, rfl⟩
    rw [coord_tuple] at h
    exact h ⟨t, (congrArg (fun f : point ⟶ line => f.left t) (lift_fst origin (𝟙 point))).symm⟩

/-- The coordinate, as an invertible function away from the origin. -/
def coordinate : Over.mk ((offGraphs originTuple).ι ≫ (line ⊗ point).hom) ⟶ gm :=
  Over.homMk (IsOpenImmersion.lift puncture.left
    ((offGraphs originTuple).ι ≫ (fst line point).left) (by
      rintro _ ⟨z, rfl⟩
      exact mem_offGraphs_origin.1 z.2)) (by
    rw [← Over.w puncture]
    exact (IsOpenImmersion.lift_fac_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (fst line point)))))

/-- The trivial torsor, trivialised by the coordinate away from the origin. -/
abbrev twistedPoint : Point line gm PUnit point :=
  twist originTuple coordinate

/-- The trivialisation by the coordinate does not give the unit point. -/
theorem twistedPoint_ne_unit :
    twistedPoint ≠ ⟨originTuple, TrivialisedTorsor.Class.unit gm _⟩ := fun hy => by
  obtain ⟨g, hg⟩ := (TrivialisedTorsorTests.trivialisation_eq_unit_iff _).1
    (eq_of_heq ((Point.mk.injEq _ _ _ _).mp hy).2)
  let c : line ⟶ gm := lineSection ≫ g
  have hmem : ∀ z : gm.left, (puncture ≫ lineSection).left z ∈ offGraphs originTuple := fun z => by
    refine mem_offGraphs_origin.2 ⟨z, ?_⟩
    have : puncture ≫ lineSection ≫ fst line point = puncture := by simp [lineSection]
    exact (congrArg (fun f : gm ⟶ line => f.left z) this).symm
  let l : gm.left ⟶ (offGraphs originTuple).toScheme :=
    IsOpenImmersion.lift (offGraphs originTuple).ι (puncture ≫ lineSection).left (by
      rintro _ ⟨z, rfl⟩
      exact ⟨⟨_, hmem z⟩, rfl⟩)
  have hl : l ≫ (offGraphs originTuple).ι = (puncture ≫ lineSection).left :=
    IsOpenImmersion.lift_fac _ _ _
  have h1 : l ≫ coordinate.left = 𝟙 gm.left := by
    rw [← cancel_mono puncture.left, Category.assoc]
    refine (congrArg (l ≫ ·) (IsOpenImmersion.lift_fac _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans ?_)
    rw [Category.id_comp]
    exact congrArg CommaMorphism.left
      (show (puncture ≫ lineSection) ≫ fst line point = puncture by simp [lineSection])
  have hc : puncture.left ≫ c.left = 𝟙 gm.left :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.left) hl.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (congrArg CommaMorphism.left hg)).trans h1)))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of (LaurentPolynomial ℚ) ⟶ CommRingCat.of (Polynomial ℚ),
      Spec.map ψ = c.left := Spec.map_surjective c.left
  rw [← hψ] at hc
  have h3 : ψ ≫ CommRingCat.ofHom (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ)) = 𝟙 _ :=
    Spec.map_injective ((Spec.map_comp ψ
      (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ)))).trans
      (hc.trans (Spec.map_id _).symm))
  have h2 : Polynomial.toLaurent (ψ.hom (LaurentPolynomial.T 1)) =
      (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) :=
    congrArg (fun f => f.hom (LaurentPolynomial.T 1)) h3
  obtain ⟨a, -, ha⟩ := Polynomial.isUnit_iff.1
    ((LaurentPolynomial.isUnit_T (R := ℚ) 1).map ψ.hom)
  rw [← ha, ← Polynomial.toLaurent_X] at h2
  exact Polynomial.X_ne_C a (Polynomial.toLaurent_injective h2).symm

open scoped MonObj in
/-- Over the origin the points are the trivial torsors trivialised by the powers of the
coordinate. -/
theorem existsUnique_eq_twist_zpow (a : (grassmannian line gm PUnit).obj (CommAlgCat.of ℚ ℚ))
    (ha : (proj line gm PUnit).app _ a = ⟨originTuple⟩) :
    ∃! n : ℤ, a = twist originTuple (coordinate ^ n) :=
  BeilinsonDrinfeldLineWitness.existsUnique_power_eq a (congrArg ULift.down ha)

/-- The rational point of the line with coordinate `r`. -/
def rational (r : ℚ) : point ⟶ line :=
  (algSpec ground).map (CommAlgCat.ofHom (Polynomial.aeval (R := ℚ) r)).op

/-- The pair of the points `0` and `1` of the line. -/
abbrev originOne : point ⟶ power line Bool :=
  tuple fun b => rational (cond b 1 0)

/-- Over the points `0` and `1` of the line a function that is invertible away from them may give
the trivial torsor a trivialisation that is not the unit. -/
theorem exists_twist_ne_unit :
    ∃ g, twist originOne g ≠ (unit line gm Bool).app (CommAlgCat.of ℚ ℚ) ⟨originOne⟩ := by
  have hle : offGraphs originOne ≤
      (𝟙 _ : line ⊗ point ⟶ line ⊗ point).left ⁻¹ᵁ offGraphs originTuple :=
    fun z hz => mem_offGraphs.2 fun i => by
      have h := mem_offGraphs.1 hz false
      rw [coord_tuple] at h ⊢
      exact h
  refine ⟨openRestriction (𝟙 _) hle ≫ coordinate, fun hy => ?_⟩
  have hc : coordinate ≫ puncture = openInclusion (offGraphs originTuple) ≫ fst line point :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  obtain ⟨h, hh⟩ := (TrivialisedTorsorTests.trivialisation_eq_unit_iff _).1
    (eq_of_heq ((Point.mk.injEq _ _ _ _).mp hy).2)
  obtain ⟨p, hp⟩ := BeilinsonDrinfeldLineWitness.exists_eq_toUnit_comp (lineSection ≫ h)
  have key : ∀ r : ℚ, r ≠ 0 → r ≠ 1 → rational r = (toUnit point ≫ p) ≫ puncture := by
    intro r h0 h1
    have hg : graph (rational r) = rational r ≫ lineSection :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [graph, lineSection]) (Subsingleton.elim _ _)
    have hr : Set.range (rational r ≫ lineSection).left ⊆ Set.range (offGraphs originOne).ι := by
      rintro _ ⟨z, rfl⟩
      refine ⟨⟨_, mem_offGraphs.2 fun b hb => ?_⟩, rfl⟩
      rw [coord_tuple] at hb
      refine Set.disjoint_left.1 (BeilinsonDrinfeldLineWitness.disjoint_graph_evalPoint
        (r := r) (s := cond b 1 0) ?_) ⟨z, congrArg (fun f : point ⟶ _ => f.left z) hg⟩ hb
      cases b <;> assumption
    let s : point ⟶ Over.mk ((offGraphs originOne).ι ≫ (line ⊗ point).hom) :=
      Over.homMk (IsOpenImmersion.lift _ _ hr)
        ((IsOpenImmersion.lift_fac_assoc _ _ hr _).trans (Over.w _))
    have hs : s ≫ openInclusion (offGraphs originOne) = rational r ≫ lineSection :=
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr)
    have h2 : s ≫ openRestriction (𝟙 _) hle ≫ coordinate = toUnit point ≫ p := by
      rw [← hh, ← Category.assoc, hs, Category.assoc, hp, ← Category.assoc]
      exact congrArg (· ≫ p) (toUnit_unique _ _)
    rw [← h2, Category.assoc, Category.assoc, hc, openRestriction_comp_inclusion_assoc,
      Category.id_comp, ← Category.assoc, hs]
    simp [lineSection]
  have h23 := BeilinsonDrinfeldLineWitness.evalPoint_injective
    ((key 2 (by norm_num) (by norm_num)).trans (key 3 (by norm_num) (by norm_num)).symm)
  norm_num at h23

/-- The unit section is not surjective, although the twisted point has a trivial torsor. -/
theorem not_surjective_unit :
    ¬ Function.Surjective ((unit line gm PUnit).app (CommAlgCat.of ℚ ℚ)) := fun h => by
  obtain ⟨⟨y⟩, hy⟩ := h twistedPoint
  obtain rfl : y = originTuple := congrArg Point.x hy
  exact twistedPoint_ne_unit hy.symm

/-- The diagonals keep the trivialisation: the twisted point over the origin goes to a point over
`(0, 0)` that is not the unit point. -/
theorem diagonal_twistedPoint_ne_unit {φ : Bool → PUnit} (hφ : Function.Surjective φ) :
    (diagonal line gm PUnit hφ).app (CommAlgCat.of ℚ ℚ) twistedPoint ≠
      (unit line gm Bool).app (CommAlgCat.of ℚ ℚ) ⟨originTuple ≫ powerMap line φ⟩ := fun h => by
  have h1 := (diagonal_bijective (G := gm) hφ originTuple).1 (a₁ := ⟨twistedPoint, rfl⟩)
    (a₂ := ⟨⟨originTuple, TrivialisedTorsor.Class.unit gm _⟩, rfl⟩)
    (Subtype.ext (h.trans (unit_diagonal hφ _ originTuple).symm))
  exact twistedPoint_ne_unit (congrArg Subtype.val h1)

end AffineLine

end AlgebraicGeometry.BeilinsonDrinfeldTests

end
