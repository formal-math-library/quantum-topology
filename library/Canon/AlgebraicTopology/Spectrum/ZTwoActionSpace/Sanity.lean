/-
Tests for the space of `ℤ/2`-actions on a spectrum.
-/
import Canon.AlgebraicTopology.Spectrum.HomotopyCategory
import Canon.AlgebraicTopology.Spectrum.ZTwoActionSpace
import Canon.Lemmas.AlgebraicTopology.BasedSpaceSpectrum
import Canon.Lemmas.AlgebraicTopology.LoopSpectrumMap
import Canon.Lemmas.Spectrum.SphereReflection
import Canon.Lemmas.Topology.BarCone
import Canon.Lemmas.Topology.BarPair
import Canon.Lemmas.Topology.BarSign
import Canon.Lemmas.Topology.BarZModTwo

/-!
# Tests for the space of `ℤ/2`-actions on a spectrum

* Homotopies and `hAut(X)`: two maps of spectra are homotopic exactly when the relation
  `CoordinateFree.Spectrum.homotopic` of the homotopy category holds, so that `hAut(X)` holds
  the maps that become isomorphisms in the homotopy category; the product of `hAut(X)` is the
  composition; isomorphisms are self homotopy equivalences, and so is every map homotopic to
  one; evaluation at a point of a level is continuous on `hAut(X)`.
* Every spectrum has the trivial action. The image of an action is connected; an action sends
  the loop of a product in `Bℤ/2` to the composite of the images of the loops, and so the image
  of the loop of the generator, run twice, is null-homotopic. If one self homotopy equivalence
  absorbs the others, the actions form a path-connected space.
* An involution `s` of a spectrum, `s ∘ s = 1`, gives the action `Bρ` of the homomorphism
  `ρ : ℤ/2 → hAut(X)` with `ρ(generator) = s`, the only action with the values
  `|ρ g₁, …, ρ gₙ; t|` on the points `|g₁, …, gₙ; t|`; the identity gives the trivial action;
  an involution joined to the identity by a path of `hAut(X)` gives an action whose loop is
  null-homotopic. If a continuous homomorphism `hAut(X) → {1, -1}` has the value `-1` on `s`,
  the action is not homotopic to a constant map, its loop is not null-homotopic, and no path
  of actions joins it to the trivial action.
* Example with a discrete level: over the inner product space `ℝ⁰`, where a spectrum is a
  based space, the spectrum of the based set `{0, 1, 2}`. Homotopic maps are equal, `hAut`
  consists of the identity and the swap of `1` and `2` and contains no constant map, and the
  sign is a continuous homomorphism to `{1, -1}`. The swap action is not the trivial action
  and is not homotopic to it: its loop is not null-homotopic, and the actions do not form a
  path-connected space. Still the trivial action is joined by a path to other actions, an
  action need not keep base points, and a function on `Bℤ/2` with a disconnected image is not
  an action. On the spectrum of a point there is exactly one action.
* Example with a contractible level: the spectrum of the unit interval, based at its middle.
  The constant map is a self homotopy equivalence and not an isomorphism; it absorbs the
  others, so the actions form a path-connected space. The flip of the interval gives an action
  that is not the trivial action and is joined to it by a path of actions.
* The topology of `hAut(X)` enters the space of actions: on the spectrum of the interval the
  contractions to the middle are a family of self homotopy equivalences, from the identity to
  the constant map, along which the middles of the loops move continuously in `B hAut(X)`;
  with the discrete topology on `hAut(X)` they could not.
* Example with two levels: over the line `ℝ`, the loop spectrum of the based set `{0, 1, 2}`,
  with that set on the level `ℝ`, its loop space on the level `0` and the structure
  homeomorphism between them. The swap of `1` and `2` is an involution of this spectrum, the
  sign is a continuous homomorphism from `hAut` to `{1, -1}`, and no path of actions joins the
  swap action to the trivial action.
* Example over a universe: for the sphere spectrum `S`, the space `hAut(S)` has two path
  components, one of which holds the identity. The other holds an involution, by which `ℤ/2`
  acts on `S`.
* The models beneath: a classifying space is path-connected; `Bℤ/2` is not a point, and the
  loop of the generator is not null-homotopic.
-/

noncomputable section

namespace CoordinateFree.Spectrum

universe u v

open CategoryTheory Simplicial Monoid

open Monoid.classifyingSpace Monoid.BarSimplex

section Homotopies

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {X Y : Spectrum.{u, v} A}

/-! ### Homotopies of maps of spectra, and the monoid `hAut(X)` -/

/-- Two maps of spectra are homotopic exactly when there is a homotopy between them in the
sense of `CoordinateFree.Prespectrum.Homotopy`, a map out of `X ∧ I₊` given on the levels: the
relation `CoordinateFree.Spectrum.homotopic` by which the homotopy category of spectra is
formed. -/
theorem homotopic_iff_homotopic (f g : X ⟶ Y) :
    Homotopic f g ↔ Spectrum.homotopic A f g := by
  constructor
  · rintro ⟨h, h0, h1, hc⟩
    exact ⟨{  map := fun V => ⟨fun p => (h p.1).hom.map V p.2, hc V⟩
              map_base := fun V t => (h t).hom.map_base V
              map_structureMap := fun V W hVW t p => (h t).hom.map_structureMap V W hVW p
              map_zero := fun V x => by rw [← h0]; rfl
              map_one := fun V x => by rw [← h1]; rfl }⟩
  · rintro ⟨H⟩
    refine ⟨fun t => ObjectProperty.homMk
      { map := fun V => ⟨fun x => H.map V (t, x),
          (H.map V).continuous.comp (Continuous.prodMk continuous_const continuous_id)⟩
        map_base := fun V => H.map_base V t
        map_structureMap := fun V W hVW p => H.map_structureMap V W hVW t p }, ?_, ?_, fun V => ?_⟩
    · exact ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
        ContinuousMap.ext fun x => H.map_zero V x))
    · exact ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
        ContinuousMap.ext fun x => H.map_one V x))
    · exact (H.map V).continuous

/-- Equivalences up to homotopy: a map of spectra homotopic to a self homotopy equivalence is
one. -/
theorem HomotopyAut.exists_of_homotopic (f : HomotopyAut X) (f' : X ⟶ X)
    (h : Homotopic f.1 f') : ∃ g : HomotopyAut X, g.1 = f' := by
  obtain ⟨k, h1, h2⟩ := f.2
  exact ⟨⟨f', k, ((h.symm).comp (Homotopic.refl k)).trans h1,
    ((Homotopic.refl k).comp h.symm).trans h2⟩, rfl⟩

/-- The topology of `hAut(X)`: the value `f_V x` of a self homotopy equivalence at a point of a
level depends continuously on it. -/
theorem HomotopyAut.continuous_apply (V : A) (x : X.obj.space V) :
    Continuous fun f : HomotopyAut X => f.1.hom.map V x :=
  (continuous_hom_apply V x).comp continuous_subtype_val

end Homotopies

namespace ZTwoActionSpace

section SelfEquivalences

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {X : Spectrum.{u, v} A}

/-! ### The elements of `hAut(X)` -/

/-- A map of spectra `f : X ⟶ X` with an inverse `g` up to the homotopy relation
`CoordinateFree.Spectrum.homotopic`, by which the homotopy category of spectra is formed, as an
element of `hAut(X)`. -/
def ofHomotopyInverse (f g : X ⟶ X) (h₁ : Spectrum.homotopic A (f ≫ g) (𝟙 X))
    (h₂ : Spectrum.homotopic A (g ≫ f) (𝟙 X)) : HomotopyAut X :=
  ⟨f, g, (homotopic_iff_homotopic _ _).2 h₁, (homotopic_iff_homotopic _ _).2 h₂⟩

/-- The monoid `hAut(X)` consists exactly of the maps of spectra that become isomorphisms in
the homotopy category of spectra: every element has an inverse up to the homotopy relation of
that category. -/
theorem exists_ofHomotopyInverse (s : HomotopyAut X) :
    ∃ (g : X ⟶ X) (h₁ : Spectrum.homotopic A (s.1 ≫ g) (𝟙 X))
      (h₂ : Spectrum.homotopic A (g ≫ s.1) (𝟙 X)), ofHomotopyInverse s.1 g h₁ h₂ = s := by
  obtain ⟨g, h₁, h₂⟩ := s.2
  exact ⟨g, (homotopic_iff_homotopic _ _).1 h₁, (homotopic_iff_homotopic _ _).1 h₂, rfl⟩

/-- The product of `hAut(X)` is the composition of maps, `(s * s')_V x = s_V (s'_V x)`, and the
unit is the identity. -/
theorem ofHomotopyInverse_mul_apply (f g f' g' : X ⟶ X)
    (h₁ : Spectrum.homotopic A (f ≫ g) (𝟙 X)) (h₂ : Spectrum.homotopic A (g ≫ f) (𝟙 X))
    (h₁' : Spectrum.homotopic A (f' ≫ g') (𝟙 X)) (h₂' : Spectrum.homotopic A (g' ≫ f') (𝟙 X))
    (V : A) (x : X.obj.space V) :
    (ofHomotopyInverse f g h₁ h₂ * ofHomotopyInverse f' g' h₁' h₂').1.hom.map V x =
        f.hom.map V (f'.hom.map V x) ∧
      (1 : HomotopyAut X).1.hom.map V x = x :=
  ⟨rfl, rfl⟩

/-- An isomorphism of spectra `X ≅ X` as an element of `hAut(X)`. -/
def ofIso (e : X ≅ X) : HomotopyAut X :=
  ⟨e.hom, e.inv, by rw [e.hom_inv_id]; exact Homotopic.refl _,
    by rw [e.inv_hom_id]; exact Homotopic.refl _⟩

/-- Every isomorphism of spectra is a self homotopy equivalence, with the inverse isomorphism
as its inverse in `hAut(X)`. -/
theorem ofIso_mul (e : X ≅ X) :
    (ofIso e).1 = e.hom ∧ ofIso e * ofIso e.symm = 1 ∧ ofIso e.symm * ofIso e = 1 :=
  ⟨rfl, Subtype.ext e.inv_hom_id, Subtype.ext e.hom_inv_id⟩

end SelfEquivalences

section General

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  (X : Spectrum.{u, v} A)

/-! ### The trivial action, and what every action satisfies -/

/-- The trivial action: the constant map at the base point of `B hAut(X)`. -/
def trivial : ZTwoActionSpace X :=
  ContinuousMap.const _ base

/-- Every spectrum has a `ℤ/2`-action, the trivial one. -/
theorem nonempty : Nonempty (ZTwoActionSpace X) :=
  ⟨trivial X⟩

variable {X}

/-- The image of an action is connected, since `Bℤ/2` is: an action is not a pair of points of
`B hAut(X)`, one for each element of the group. -/
theorem isPreconnected_range (a : ZTwoActionSpace X) : IsPreconnected (Set.range a) :=
  _root_.isPreconnected_range a.continuous

/-- An action turns the multiplication of the group into the composition of loops: the loop of
a product `g h` in `Bℤ/2` goes to a loop homotopic to the image of the loop of `g` followed by
the image of the loop of `h`. -/
theorem map_edge_mul_homotopic (a : ZTwoActionSpace X) (g h : Multiplicative (ZMod 2)) :
    ((edge (g * h)).map a.continuous).Homotopic
      (((edge g).map a.continuous).trans ((edge h).map a.continuous)) := by
  have key := (edge_mul_homotopic g h).map (show C(_, _) from a)
  rwa [Path.map_trans] at key

/-- The group has order two: the image of the loop of the generator of `ℤ/2`, run twice, is a
null-homotopic loop of `B hAut(X)`. -/
theorem map_edge_gen_trans_self_homotopic_refl (a : ZTwoActionSpace X) :
    (((edge ZModTwo.gen).map a.continuous).trans
      ((edge ZModTwo.gen).map a.continuous)).Homotopic (Path.refl (a base)) := by
  have h := map_edge_mul_homotopic a ZModTwo.gen ZModTwo.gen
  rw [ZModTwo.gen_mul_gen, edge_one] at h
  exact h.symm

/-- An action sees the spectrum only up to homotopy. If some self homotopy equivalence `z`
absorbs every other one composed after it, as a constant map does on a contractible spectrum,
then the classifying space `B hAut(X)` contracts and the actions form a path-connected
space. -/
theorem pathConnectedSpace_of_mul_eq {z : HomotopyAut X} (hz : ∀ m, z * m = z) :
    PathConnectedSpace (ZTwoActionSpace X) :=
  pathConnectedSpace_continuousMap_of_mul_eq hz _

end General

section Involutions

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {X : Spectrum.{0, 0} A}

/-! ### The action of an involution -/

/-- The action of a self homotopy equivalence `s` with `s ∘ s = 1`, an involution of the
spectrum: the map `Bρ` of classifying spaces of the homomorphism `ρ : ℤ/2 → hAut(X)` that
sends the generator to `s`. -/
def ofInvolution (s : HomotopyAut X) (hs : s * s = 1) : ZTwoActionSpace X :=
  (Monoid.classifyingSpaceMap (ZModTwo.hom s hs) continuous_of_discreteTopology).hom

/-- An involution `s` gives exactly one action that sends the point `|g₁, …, gₙ; t|` of
`Bℤ/2` to the point `|ρ g₁, …, ρ gₙ; t|` of `B hAut(X)`, for the homomorphism `ρ` of `s`. -/
theorem existsUnique_apply_cell (s : HomotopyAut X) (hs : s * s = 1) :
    ∃! a : ZTwoActionSpace X, ∀ (n : ℕ) (x : BarSimplex (Multiplicative (ZMod 2)) n)
      (t : SimplexCategory.toTop.{0}.obj ⦋n⦌), a (cell x t) = cell (push (ZModTwo.hom s hs) x) t :=
  ⟨ofInvolution s hs, fun _ x t => classifyingSpaceMap_cell _ _ x t, fun b hb =>
    ContinuousMap.ext fun p => by
      obtain ⟨n, x, t, rfl⟩ := exists_cell p
      exact (hb n x t).trans (classifyingSpaceMap_cell _ _ x t).symm⟩

/-- The action of an involution `s` sends the loop of the generator of `ℤ/2` to the loop of
`s`, and the base point to the base point. -/
theorem ofInvolution_edge (s : HomotopyAut X) (hs : s * s = 1) (r : unitInterval) :
    ofInvolution s hs (edge ZModTwo.gen r) = edge s r ∧ ofInvolution s hs base = base :=
  ⟨(classifyingSpaceMap_edge _ _ _ r).trans (by rw [ZModTwo.hom_gen]),
    classifyingSpaceMap_base _ _⟩

/-- The action of the identity is the trivial action. -/
theorem ofInvolution_one : ofInvolution (1 : HomotopyAut X) (one_mul 1) = trivial X := by
  have key : ∀ (ρ : Multiplicative (ZMod 2) →* HomotopyAut X) (hρ : Continuous ρ), ρ = 1 →
      ∀ p, (Monoid.classifyingSpaceMap ρ hρ).hom p = base := by
    rintro ρ hρ rfl p
    exact classifyingSpaceMap_one hρ p
  exact ContinuousMap.ext fun p => key _ _ (MonoidHom.ext fun g => by
    rcases ZModTwo.eq_one_or_eq_gen g with rfl | rfl
    · exact map_one _
    · exact ZModTwo.hom_gen _ _) p

/-- The topology of `hAut(X)` enters. If the involution `s` is joined to the identity by a path
of self homotopy equivalences, its action sends the loop of the generator to a null-homotopic
loop. -/
theorem ofInvolution_map_edge_homotopic_refl (s : HomotopyAut X) (hs : s * s = 1)
    (h : Joined s 1) :
    ((edge ZModTwo.gen).map (ofInvolution s hs).continuous).Homotopic
      (Path.refl (ofInvolution s hs base)) := by
  obtain ⟨F⟩ := edge_one (M := HomotopyAut X) ▸ edge_homotopic_of_joined h
  have hb : ofInvolution s hs base = base := (ofInvolution_edge s hs 0).2
  exact ⟨{  toFun := F
            continuous_toFun := F.continuous
            map_zero_left := fun r => (F.apply_zero r).trans (ofInvolution_edge s hs r).1.symm
            map_one_left := fun r => (F.apply_one r).trans hb.symm
            prop' := fun t r hr => by
              rcases hr with rfl | rfl
              · exact (F.source t).trans
                  (hb.symm.trans (congrArg _ (edge ZModTwo.gen).source.symm))
              · exact (F.target t).trans
                  (hb.symm.trans (congrArg _ (edge ZModTwo.gen).target.symm)) }⟩

end Involutions

section Sign

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {X : Spectrum.{0, 0} A}

/-! ### Actions told apart by a sign -/

/-- The action of an involution `s` is not homotopic to a constant map, in particular not to
the trivial action, as soon as a continuous homomorphism `χ : hAut(X) → {1, -1}` has the value
`-1` on `s`: `χ` pulls a covering of `B{1, -1}` with two sheets back to `B hAut(X)`, along
which the loop of `s` does not lift to a loop. -/
theorem ofInvolution_not_homotopic_const (χ : HomotopyAut X →* ℤˣ) (hχ : Continuous χ)
    (s : HomotopyAut X) (hs : s * s = 1) (h : χ s = -1)
    (c : Monoid.classifyingSpace (HomotopyAut X)) :
    ¬ ContinuousMap.Homotopic (ofInvolution s hs) (ContinuousMap.const _ c) :=
  not_homotopic_const_of_sign χ hχ (ofInvolution s hs) ZModTwo.gen s
    (fun r => (ofInvolution_edge s hs r).1) h c

/-- The monodromy of such an action: the loop of the generator of `ℤ/2` goes to a loop of
`B hAut(X)` that is not null-homotopic. -/
theorem ofInvolution_map_edge_not_homotopic_refl (χ : HomotopyAut X →* ℤˣ) (hχ : Continuous χ)
    (s : HomotopyAut X) (hs : s * s = 1) (h : χ s = -1) :
    ¬ ((edge ZModTwo.gen).map (ofInvolution s hs).continuous).Homotopic
      (Path.refl (ofInvolution s hs base)) := by
  rintro ⟨F⟩
  have h1 := sign_eq_one_of_homotopy_const χ hχ s F.toContinuousMap
    (fun r => (F.apply_zero r).trans (ofInvolution_edge s hs r).1)
    (fun t => (F.source t).trans (F.target t).symm)
    (fun r => (F.apply_one r).trans (F.apply_one 0).symm)
  rw [h] at h1
  exact absurd h1 (by decide)

/-- No path of actions joins such an action to the trivial action: along the path the loop of
`s` would become constant. So the actions do not form a path-connected space. -/
theorem not_joined_trivial_of_sign (χ : HomotopyAut X →* ℤˣ) (hχ : Continuous χ)
    (s : HomotopyAut X) (hs : s * s = 1) (h : χ s = -1) :
    ¬ Joined (ofInvolution s hs) (trivial X) ∧ ¬ PathConnectedSpace (ZTwoActionSpace X) := by
  have key : ¬ Joined (ofInvolution s hs) (trivial X) := by
    rintro ⟨γ⟩
    have hγ : Continuous fun t : unitInterval =>
        (show C(_, _) from γ t).comp (edge ZModTwo.gen).toContinuousMap :=
      (ContinuousMap.continuous_precomp _).comp γ.continuous
    have h1 := sign_eq_one_of_homotopy_const χ hχ s
      ⟨fun q : unitInterval × unitInterval =>
        ((show C(_, _) from γ q.1).comp (edge ZModTwo.gen).toContinuousMap) q.2,
        (hγ.comp continuous_fst).eval continuous_snd⟩
      (fun r => by
        show (show C(_, _) from γ 0) (edge ZModTwo.gen r) = _
        rw [γ.source]
        exact (ofInvolution_edge s hs r).1)
      (fun t => by
        show (show C(_, _) from γ t) (edge ZModTwo.gen 0) =
          (show C(_, _) from γ t) (edge ZModTwo.gen 1)
        rw [(edge ZModTwo.gen).source, (edge ZModTwo.gen).target])
      (fun r => by
        show (show C(_, _) from γ 1) (edge ZModTwo.gen r) =
          (show C(_, _) from γ 1) (edge ZModTwo.gen 0)
        rw [γ.target]
        rfl)
    rw [h] at h1
    exact absurd h1 (by decide)
  exact ⟨key, fun H => key (H.joined _ _)⟩

end Sign

section Discrete

/-! ### A spectrum with a discrete level: the based set `{0, 1, 2}` and its swap -/

/-- Between spectra over the inner product space `ℝ⁰`, where a spectrum is a based space,
homotopic maps into a spectrum with a discrete level are equal. -/
theorem eq_of_homotopic {X Y : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet ZeroSpace)}
    [DiscreteTopology (Y.obj.space zeroIdx)] {f g : X ⟶ Y} (h : Homotopic f g) : f = g := by
  obtain ⟨k, h0, h1, hc⟩ := h
  exact h0.symm.trans ((eq_of_continuous k (hc zeroIdx)).trans h1)

/-- A self homotopy equivalence of the spectrum of the based set `{0, 1, 2}` is injective on
the level: it has an inverse up to homotopy, and homotopic maps are equal here. -/
theorem level_injective (f : HomotopyAut (ofBasedSpace (Fin 3) 0)) :
    Function.Injective (f.1.hom.map zeroIdx) := by
  obtain ⟨g, h1, -⟩ := f.2
  have h := eq_of_homotopic h1
  exact Function.LeftInverse.injective (g := g.hom.map zeroIdx) fun x =>
    congrArg (fun k : ofBasedSpace (Fin 3) 0 ⟶ ofBasedSpace (Fin 3) 0 => k.hom.map zeroIdx x) h

/-- The swap of the points `1` and `2` of the based set `{0, 1, 2}`, a self homotopy
equivalence of its spectrum: it is its own inverse. -/
def swapAut : HomotopyAut (ofBasedSpace (Fin 3) 0) :=
  have e : ofBasedMap swapMap swapMap_zero ≫ ofBasedMap swapMap swapMap_zero =
      𝟙 (ofBasedSpace (Fin 3) 0) := zeroSpace_hom_ext fun x => swapMap_swapMap x
  ⟨ofBasedMap swapMap swapMap_zero, ofBasedMap swapMap swapMap_zero, e ▸ Homotopic.refl _,
    e ▸ Homotopic.refl _⟩

/-- The swap is an involution of the spectrum, and it is not the identity: on the level it
sends the point `1` to the point `2`. -/
theorem swapAut_mul_self :
    swapAut * swapAut = 1 ∧ swapAut ≠ 1 ∧ swapAut.1.hom.map zeroIdx 1 = 2 :=
  ⟨Subtype.ext (zeroSpace_hom_ext fun x => swapMap_swapMap x), fun h =>
    absurd (congrArg (fun f : HomotopyAut (ofBasedSpace (Fin 3) 0) => f.1.hom.map zeroIdx 1) h)
      (by decide), rfl⟩

/-- The sign of a self homotopy equivalence of the spectrum of the based set `{0, 1, 2}`: `1`
if it fixes the point `1` and `-1` if it does not. It is a homomorphism to the group
`{1, -1}`. -/
def signHom : HomotopyAut (ofBasedSpace (Fin 3) 0) →* ℤˣ where
  toFun f := signOf (f.1.hom.map zeroIdx)
  map_one' := signOf_id
  map_mul' f g := signOf_comp _ _ (f.1.hom.map_base zeroIdx) (g.1.hom.map_base zeroIdx)
    (level_injective f) (level_injective g)

/-- The sign is continuous on `hAut`, and its value on the swap is `-1`. -/
theorem continuous_signHom : Continuous signHom ∧ signHom swapAut = -1 :=
  ⟨(continuous_of_discreteTopology (f := fun x : Fin 3 => if x = 1 then (1 : ℤˣ) else -1)).comp
    (HomotopyAut.continuous_apply (X := ofBasedSpace (Fin 3) 0) zeroIdx 1), signOf_swapMap⟩

/-- The monoid `hAut` of the spectrum of the based set `{0, 1, 2}` has two elements, the
identity and the swap. Self homotopy equivalences, not all self-maps: none of them is constant
on the level. -/
theorem eq_one_or_eq_swapAut (f : HomotopyAut (ofBasedSpace (Fin 3) 0)) :
    (f = 1 ∨ f = swapAut) ∧ f.1.hom.map zeroIdx 1 ≠ f.1.hom.map zeroIdx 2 := by
  refine ⟨?_, fun h => absurd (level_injective f h) (by decide)⟩
  rcases eq_id_or_eq_swapMap _ (f.1.hom.map_base zeroIdx) (level_injective f) with h | h
  · exact Or.inl (Subtype.ext (zeroSpace_hom_ext fun x => congrFun h x))
  · exact Or.inr (Subtype.ext (zeroSpace_hom_ext fun x => congrFun h x))

/-- The group `ℤ/2` acts on the spectrum of the based set `{0, 1, 2}` by the swap of the points
`1` and `2`. -/
def swapAction : ZTwoActionSpace (ofBasedSpace (Fin 3) 0) :=
  ofInvolution swapAut swapAut_mul_self.1

/-- The swap action sends the loop of the generator of `ℤ/2` to the loop of the swap. -/
theorem swapAction_edge (r : unitInterval) : swapAction (edge ZModTwo.gen r) = edge swapAut r :=
  (ofInvolution_edge _ _ r).1

/-- The sign as a real function on `hAut`. -/
def signReal : C(HomotopyAut (ofBasedSpace (Fin 3) 0), ℝ) :=
  ⟨fun f => ((signHom f : ℤ) : ℝ),
    (continuous_of_discreteTopology (f := fun ε : ℤˣ => ((ε : ℤ) : ℝ))).comp
      continuous_signHom.1⟩

/-- The sign takes different values on the swap and on the identity. -/
theorem signReal_swapAut_ne : signReal swapAut ≠ signReal 1 := by
  show (((signHom swapAut : ℤˣ) : ℤ) : ℝ) ≠ (((signHom 1 : ℤˣ) : ℤ) : ℝ)
  rw [continuous_signHom.2, map_one]
  norm_num

/-- The swap action is not the trivial action: at the middle of the loop of the generator the
two differ. -/
theorem swapAction_ne_trivial :
    swapAction (cell (single ZModTwo.gen) mid) ≠
        trivial (ofBasedSpace (Fin 3) 0) (cell (single ZModTwo.gen) mid) ∧
      swapAction ≠ trivial (ofBasedSpace (Fin 3) 0) := by
  have key : swapAction (cell (single ZModTwo.gen) mid) ≠ base := by
    have h : swapAction (cell (single ZModTwo.gen) mid) = cell (single swapAut) mid :=
      (classifyingSpaceMap_cell _ _ _ _).trans (by rw [push_single, ZModTwo.hom_gen])
    rw [h]
    exact cell_single_mid_ne_base signReal signReal_swapAut_ne
  exact ⟨key, fun h => key (by rw [h]; rfl)⟩

/-- The swap action is not homotopic to the trivial action, and its monodromy is not trivial:
the loop of the generator of `ℤ/2` goes to a loop of `B hAut` that is not null-homotopic. -/
theorem swapAction_not_homotopic_trivial :
    ¬ ContinuousMap.Homotopic swapAction (trivial (ofBasedSpace (Fin 3) 0)) ∧
      ¬ ((edge ZModTwo.gen).map swapAction.continuous).Homotopic
        (Path.refl (swapAction base)) :=
  ⟨ofInvolution_not_homotopic_const signHom continuous_signHom.1 swapAut _
      continuous_signHom.2 base,
    ofInvolution_map_edge_not_homotopic_refl signHom continuous_signHom.1 swapAut _
      continuous_signHom.2⟩

/-- The `ℤ/2`-actions on the spectrum of the based set `{0, 1, 2}` do not form a path-connected
space: no path of actions joins the swap action to the trivial action. -/
theorem not_pathConnectedSpace_swap :
    ¬ PathConnectedSpace (ZTwoActionSpace (ofBasedSpace (Fin 3) 0)) :=
  (not_joined_trivial_of_sign signHom continuous_signHom.1 swapAut swapAut_mul_self.1
    continuous_signHom.2).2

/-- The actions form a space, and the classifying space `B hAut(X)` is one: the trivial action
is joined by a path to another action, the constant map at the middle of the loop of the
swap. -/
theorem exists_ne_joined :
    ∃ a b : ZTwoActionSpace (ofBasedSpace (Fin 3) 0), a ≠ b ∧ Joined a b := by
  have hne := cell_single_mid_ne_base signReal signReal_swapAut_ne
  obtain ⟨γ⟩ := PathConnectedSpace.joined
    (base : Monoid.classifyingSpace (HomotopyAut (ofBasedSpace (Fin 3) 0)))
    (cell (single swapAut) mid)
  exact ⟨trivial _, ContinuousMap.const _ (cell (single swapAut) mid), fun h =>
    hne (congrArg (fun a : ZTwoActionSpace (ofBasedSpace (Fin 3) 0) => a base) h).symm,
    ⟨{  toFun := fun t => ContinuousMap.const _ (γ t)
        continuous_toFun := ContinuousMap.continuous_const'.comp γ.continuous
        source' := by rw [γ.source]; rfl
        target' := by rw [γ.target] }⟩⟩

/-- A map of spaces, with no base point kept: an action need not send the base point of
`Bℤ/2` to the base point of `B hAut(X)`. -/
theorem exists_apply_base_ne_base :
    ∃ a : ZTwoActionSpace (ofBasedSpace (Fin 3) 0), a base ≠ base :=
  ⟨ContinuousMap.const _ (cell (single swapAut) mid),
    cell_single_mid_ne_base signReal signReal_swapAut_ne⟩

/-- What fails: the function on `Bℤ/2` that sends the base point to the base point of
`B hAut(X)` and every other point to the middle of the loop of the swap is not an action. -/
theorem exists_function_ne_action :
    ∃ f : Monoid.classifyingSpace (Multiplicative (ZMod 2)) →
        Monoid.classifyingSpace (HomotopyAut (ofBasedSpace (Fin 3) 0)),
      ∀ a : ZTwoActionSpace (ofBasedSpace (Fin 3) 0), ⇑a ≠ f := by
  classical
  refine ⟨fun p => if p = base then base else cell (single swapAut) mid, fun a h => ?_⟩
  refine not_isPreconnected_pair signReal signReal_swapAut_ne (s := Set.range a) ⟨base, ?_⟩
    ⟨cell (single ZModTwo.gen) mid, ?_⟩ ?_ (isPreconnected_range a)
  · rw [h]
    exact if_pos rfl
  · rw [h]
    exact if_neg cell_single_gen_mid_ne_base
  · rintro _ ⟨p, rfl⟩
    rw [h]
    by_cases hp : p = base
    · exact Or.inl (if_pos hp)
    · exact Or.inr (if_neg hp)

/-- On the spectrum of a point the group `ℤ/2` has exactly one action: the only self-map is
the identity, and the classifying space of the trivial monoid is a point. -/
theorem unique_of_point : Nonempty (Unique (ZTwoActionSpace (ofBasedSpace PUnit PUnit.unit))) :=
  haveI : Subsingleton (HomotopyAut (ofBasedSpace PUnit PUnit.unit)) :=
    ⟨fun _ _ => Subtype.ext (zeroSpace_hom_ext fun _ => rfl)⟩
  ⟨{ default := trivial _
     uniq := fun _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _ }⟩

end Discrete

section Interval

/-! ### A contractible spectrum: the unit interval, based at its middle -/

/-- On the spectrum of the unit interval, based at its middle, the identity is homotopic to
the constant map at the base point: the interval contracts to its middle. -/
theorem homotopic_id_const :
    Homotopic (𝟙 (ofBasedSpace unitInterval half))
      (ofBasedMap (ContinuousMap.const _ half) rfl) :=
  ⟨fun t => ofBasedMap (shrinkMap t) (shrinkMap_half t), zeroSpace_hom_ext shrinkMap_zero,
    zeroSpace_hom_ext shrinkMap_one, fun _ => continuous_shrinkMap⟩

/-- Self homotopy equivalences, not only isomorphisms: the constant map at the base point is a
self homotopy equivalence of the spectrum of the interval, with the identity as an inverse up
to homotopy. -/
def constAut : HomotopyAut (ofBasedSpace unitInterval half) :=
  ⟨ofBasedMap (ContinuousMap.const _ half) rfl, 𝟙 _,
    by rw [Category.comp_id]; exact homotopic_id_const.symm,
    by rw [Category.id_comp]; exact homotopic_id_const.symm⟩

/-- The constant map absorbs every self homotopy equivalence composed after it, and so it has
no inverse in `hAut`: it is not an isomorphism of spectra. -/
theorem constAut_mul (m : HomotopyAut (ofBasedSpace unitInterval half)) :
    constAut * m = constAut ∧ constAut * m ≠ 1 := by
  have h : constAut * m = constAut := Subtype.ext (zeroSpace_hom_ext fun _ => rfl)
  refine ⟨h, fun h1 => ?_⟩
  have h2 := congrArg (fun f : HomotopyAut (ofBasedSpace unitInterval half) =>
    ((f.1.hom.map zeroIdx 0 : unitInterval) : ℝ)) (h.symm.trans h1)
  have h3 : (1 / 2 : ℝ) = 0 := h2
  norm_num at h3

/-- An action sees the spectrum only up to homotopy: on the spectrum of the interval, which is
contractible, the `ℤ/2`-actions form a path-connected space. With the isomorphisms of spectra
in place of the self homotopy equivalences this would fail. -/
theorem pathConnectedSpace_interval :
    PathConnectedSpace (ZTwoActionSpace (ofBasedSpace unitInterval half)) :=
  pathConnectedSpace_of_mul_eq fun m => (constAut_mul m).1

/-- The flip `r ↦ 1 - r` of the interval about its middle, an involution of the spectrum. -/
def flipAut : HomotopyAut (ofBasedSpace unitInterval half) :=
  have e : ofBasedMap flipMap flipMap_half ≫ ofBasedMap flipMap flipMap_half =
      𝟙 (ofBasedSpace unitInterval half) := zeroSpace_hom_ext flipMap_flipMap
  ⟨ofBasedMap flipMap flipMap_half, ofBasedMap flipMap flipMap_half, e ▸ Homotopic.refl _,
    e ▸ Homotopic.refl _⟩

/-- The flip is an involution that exchanges the two ends of the interval. -/
theorem flipAut_mul_self : flipAut * flipAut = 1 ∧ flipAut.1.hom.map zeroIdx 0 = 1 :=
  ⟨Subtype.ext (zeroSpace_hom_ext flipMap_flipMap), flipMap_zero⟩

/-- The group `ℤ/2` acts on the spectrum of the interval by the flip. -/
def flipAction : ZTwoActionSpace (ofBasedSpace unitInterval half) :=
  ofInvolution flipAut flipAut_mul_self.1

/-- The flip action is not the trivial action, and yet a path of actions joins the two: the
flip is no more than the identity up to homotopy. Compare the swap action on the based set
`{0, 1, 2}`, which no path joins to the trivial action. -/
theorem flipAction_ne_trivial :
    flipAction ≠ trivial (ofBasedSpace unitInterval half) ∧
      Joined flipAction (trivial (ofBasedSpace unitInterval half)) := by
  let φ : C(HomotopyAut (ofBasedSpace unitInterval half), ℝ) :=
    ⟨fun f => ((f.1.hom.map zeroIdx 0 : unitInterval) : ℝ), continuous_subtype_val.comp
      (HomotopyAut.continuous_apply (X := ofBasedSpace unitInterval half) zeroIdx 0)⟩
  have hφ : φ flipAut ≠ φ 1 := by
    show ((flipMap 0 : unitInterval) : ℝ) ≠ ((0 : unitInterval) : ℝ)
    rw [flipMap_zero]
    exact one_ne_zero
  have key : flipAction (cell (single ZModTwo.gen) mid) ≠ base := by
    have h : flipAction (cell (single ZModTwo.gen) mid) = cell (single flipAut) mid :=
      (classifyingSpaceMap_cell _ _ _ _).trans (by rw [push_single, ZModTwo.hom_gen])
    rw [h]
    exact cell_single_mid_ne_base φ hφ
  exact ⟨fun h => key (by rw [h]; rfl), pathConnectedSpace_interval.joined _ _⟩

end Interval

section Topology

/-! ### The topology of `hAut(X)` -/

/-- The contraction of the interval to its middle, up to the time `t`, as a self homotopy
equivalence of the spectrum of the interval: it is homotopic to the identity, through the
contractions up to the times `s t`. -/
def shrinkAut (t : unitInterval) : HomotopyAut (ofBasedSpace unitInterval half) :=
  have h : Homotopic (𝟙 (ofBasedSpace unitInterval half))
      (ofBasedMap (shrinkMap t) (shrinkMap_half t)) :=
    ⟨fun s => ofBasedMap (shrinkMap (s * t)) (shrinkMap_half _),
      zeroSpace_hom_ext fun r =>
        (congrArg (fun u => shrinkMap u r) (zero_mul t)).trans (shrinkMap_zero r),
      zeroSpace_hom_ext fun r => congrArg (fun u => shrinkMap u r) (one_mul t),
      fun _ => continuous_shrinkMap_mul t⟩
  ⟨ofBasedMap (shrinkMap t) (shrinkMap_half t), 𝟙 _,
    by rw [Category.comp_id]; exact h.symm, by rw [Category.id_comp]; exact h.symm⟩

/-- The topology of `hAut(X)` enters the space of actions. On the spectrum of the interval the
contractions `γ t` of the interval to its middle are a family of self homotopy equivalences
from the identity to the constant map, and the constant maps `Bℤ/2 → B hAut(X)` at the middles
of the loops of the `γ t` are a continuous path `a` in the space of actions. With the discrete
topology on `hAut(X)` no such path over a family with different ends would exist. -/
theorem exists_path_const_cell :
    ∃ (γ : unitInterval → HomotopyAut (ofBasedSpace unitInterval half))
      (a : C(unitInterval, ZTwoActionSpace (ofBasedSpace unitInterval half))),
      γ 0 ≠ γ 1 ∧ ∀ t p, a t p = cell (single (γ t)) mid := by
  have hγ : Continuous shrinkAut := Continuous.subtype_mk continuous_ofBasedMap_shrinkMap _
  refine ⟨shrinkAut, ⟨fun t => ContinuousMap.const _ (cell (single (shrinkAut t)) mid),
    ContinuousMap.continuous_const'.comp (continuous_cell.comp
      ((BarSimplex.continuous_single.comp hγ).prodMk continuous_const))⟩, fun h => ?_,
    fun _ _ => rfl⟩
  have h2 := congrArg (fun f : HomotopyAut (ofBasedSpace unitInterval half) =>
    ((f.1.hom.map zeroIdx 0 : unitInterval) : ℝ)) h
  have h3 : (1 - (0 : ℝ)) * 0 + (0 : ℝ) * (1 / 2) = (1 - (1 : ℝ)) * 0 + (1 : ℝ) * (1 / 2) := h2
  norm_num at h3

end Topology

section Line

open LoopSpectrum

/-! ### A spectrum over the line: the loop spectrum of the based set `{0, 1, 2}` -/

/-- The swap of the points `1` and `2` of the based set `{0, 1, 2}` on its loop spectrum over
the line, the spectrum with the set `{0, 1, 2}` on the level `ℝ` and its loop space on the
level `0`: a self homotopy equivalence that is its own inverse. -/
def lineSwapAut : HomotopyAut (loopSpec (0 : Fin 3)) :=
  have e : loopMap swapMap swapMap_zero ≫ loopMap swapMap swapMap_zero =
      𝟙 (loopSpec (0 : Fin 3)) := by
    rw [loopMap_comp, ← loopMap_id]
    congr 1
    exact ContinuousMap.ext swapMap_swapMap
  ⟨loopMap swapMap swapMap_zero, loopMap swapMap swapMap_zero, e ▸ Homotopic.refl _,
    e ▸ Homotopic.refl _⟩

/-- A self homotopy equivalence of the loop spectrum of `{0, 1, 2}` induces an injective map on
the points of the level `ℝ`: it has an inverse up to homotopy, and a homotopy does not move
the points of a discrete level. -/
theorem levelMap_injective (f : HomotopyAut (loopSpec (0 : Fin 3))) :
    Function.Injective (levelMap f.1) := by
  obtain ⟨g, ⟨h, h0, h1, hc⟩, -⟩ := f.2
  have key := levelMap_eq_of_continuous h (hc topIdx)
  rw [h0, h1, levelMap_comp, levelMap_id] at key
  exact Function.LeftInverse.injective (g := levelMap g) fun x => congrFun key x

/-- The sign of a self homotopy equivalence of the loop spectrum of `{0, 1, 2}`: `1` if it
fixes the point `1` of the level `ℝ` and `-1` if it does not. -/
def lineSignHom : HomotopyAut (loopSpec (0 : Fin 3)) →* ℤˣ where
  toFun f := signOf (levelMap f.1)
  map_one' := signOf_id
  map_mul' f g := (congrArg signOf (levelMap_comp g.1 f.1)).trans
    (signOf_comp _ _ (levelMap_base f.1) (levelMap_base g.1) (levelMap_injective f)
      (levelMap_injective g))

/-- The sign is a continuous homomorphism on `hAut`, and its value on the swap is `-1`. -/
theorem continuous_lineSignHom : Continuous lineSignHom ∧ lineSignHom lineSwapAut = -1 :=
  ⟨(continuous_of_discreteTopology (f := fun x : Fin 3 => if x = 1 then (1 : ℤˣ) else -1)).comp
    ((continuous_levelMap_apply (1 : Fin 3)).comp continuous_subtype_val), signOf_swapMap⟩

/-- The swap is an involution of the loop spectrum, and it is not the identity: on the points
of the level `ℝ` it sends `1` to `2`. -/
theorem lineSwapAut_mul_self :
    lineSwapAut * lineSwapAut = 1 ∧ lineSwapAut ≠ 1 ∧ levelMap lineSwapAut.1 1 = 2 := by
  refine ⟨Subtype.ext ?_, fun h => ?_, rfl⟩
  · show loopMap swapMap swapMap_zero ≫ loopMap swapMap swapMap_zero = 𝟙 (loopSpec (0 : Fin 3))
    rw [loopMap_comp, ← loopMap_id]
    congr 1
    exact ContinuousMap.ext swapMap_swapMap
  · have h2 := congrArg lineSignHom h
    rw [continuous_lineSignHom.2, map_one] at h2
    exact absurd h2 (by decide)

/-- The group `ℤ/2` acts on the loop spectrum of the based set `{0, 1, 2}` over the line by the
swap of the points `1` and `2`. -/
def lineSwapAction : ZTwoActionSpace (loopSpec (0 : Fin 3)) :=
  ofInvolution lineSwapAut lineSwapAut_mul_self.1

/-- A spectrum with more than one level. On the loop spectrum of the based set `{0, 1, 2}` over
the line the swap action is not homotopic to the trivial action, no path of actions joins the
two, and so the `ℤ/2`-actions on this spectrum do not form a path-connected space. -/
theorem lineSwapAction_not_joined_trivial :
    ¬ ContinuousMap.Homotopic lineSwapAction (trivial (loopSpec (0 : Fin 3))) ∧
      ¬ Joined lineSwapAction (trivial (loopSpec (0 : Fin 3))) ∧
      ¬ PathConnectedSpace (ZTwoActionSpace (loopSpec (0 : Fin 3))) :=
  ⟨ofInvolution_not_homotopic_const lineSignHom continuous_lineSignHom.1 lineSwapAut _
      continuous_lineSignHom.2 base,
    not_joined_trivial_of_sign lineSignHom continuous_lineSignHom.1 lineSwapAut
      lineSwapAut_mul_self.1 continuous_lineSignHom.2⟩

end Line

section Sphere

open sphereSpectrum (full)

/-! ### The sphere spectrum over a universe -/

/-- Over a universe, the group `ℤ/2` acts on the sphere spectrum `S` by an involution `s` that no
path of self homotopy equivalences joins to the identity, and these two represent all path
components of `hAut(S)`: as a set, `π₀ hAut(S)` is `{1, -1}`, the units of `π₀ S = ℤ`. -/
theorem exists_action_sphereSpectrum (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] :
    ∃ (a : ZTwoActionSpace (full U)) (s : HomotopyAut (full U)), s * s = 1 ∧ ¬ Joined s 1 ∧
      (∀ f, Joined f 1 ∨ Joined f s) ∧ ∀ r, a (edge ZModTwo.gen r) = edge s r := by
  obtain ⟨s, hs, h1, h2⟩ := sphereSpectrum.exists_involution (U := U)
  exact ⟨ofInvolution s hs, s, hs, h1, h2, fun r => (ofInvolution_edge s hs r).1⟩

end Sphere

section Models

/-! ### The classifying spaces beneath -/

/-- The classifying space of a monoid with a topology is path-connected. -/
theorem classifyingSpace_pathConnected (M : Type u) [Monoid M] [TopologicalSpace M] :
    PathConnectedSpace (Monoid.classifyingSpace M) :=
  inferInstance

/-- The classifying space `Bℤ/2` is not a point, and its fundamental group sees the group: the
loop of the generator is not null-homotopic, while the loop of the unit is constant. -/
theorem classifyingSpace_zmodTwo :
    ¬ Subsingleton (Monoid.classifyingSpace (Multiplicative (ZMod 2))) ∧
      ¬ (edge ZModTwo.gen).Homotopic (Path.refl base) ∧
      edge (1 : Multiplicative (ZMod 2)) = Path.refl base :=
  ⟨fun _ => cell_single_gen_mid_ne_base (Subsingleton.elim _ _), fun h => absurd
    ((sign_eq_one_of_edge_homotopic_refl (ZModTwo.hom (-1 : ℤˣ) (by decide))
      continuous_of_discreteTopology ZModTwo.gen h).symm.trans (ZModTwo.hom_gen _ _)) (by decide),
    edge_one⟩

end Models

end ZTwoActionSpace

end CoordinateFree.Spectrum

end
