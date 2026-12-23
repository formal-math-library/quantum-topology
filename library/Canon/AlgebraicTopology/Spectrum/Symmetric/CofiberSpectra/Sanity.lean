import Canon.AlgebraicTopology.Spectrum.Symmetric.CofiberSpectra
import Canon.Models.CofiberSpectra.Inhabitants

namespace CofiberSpectra.Sanity

open CategoryTheory Limits OnePoint

universe u

section Rows

open unitInterval

variable {X Y : TopSpectrum.{u}}

/-- The structure map of a suspension spectrum acts on the `Xₙ` coordinate and keeps the
suspension coordinate, `σ(t, [x, s]) = [σ(t, x), s]` (the print's `Id ∧ σₙ`). -/
theorem suspSpectrum_σ (S : SuspSpectrum X) (n : ℕ) (t : sphere 1) (x : X.X n) (s : I) :
    S.spectrum.σ n t (S.level n (Quot.mk _ (x, s))) =
      S.level (n + 1) (Quot.mk _ (X.σ n t x, s)) :=
  S.level_σ n t x s

/-- Separation: in a suspension spectrum the class of `(x, s)` with `x` off the basepoint and
`0 < s < 1` is not the basepoint; a level that collapsed all of `Xₙ × I` would fail this. -/
theorem suspSpectrum_level_ne_base (S : SuspSpectrum X) (n : ℕ) (x : X.X n)
    (hx : x ≠ X.base n) (s : I) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    S.level n (Quot.mk _ (x, s)) ≠ S.spectrum.base n := by
  rw [← S.level_base n]
  intro h
  have h' := congrArg (Quot.lift (fun p : X.X n × I => PointedTopCat.SuspensionCollapsed
    (X.base n) p) (fun _ _ hpq => propext ⟨fun _ => hpq.2, fun _ => hpq.1⟩))
    ((S.level n).injective h)
  have hc : PointedTopCat.SuspensionCollapsed (X.base n) (x, s) := cast h'.symm (Or.inl rfl)
  rcases hc with h | h | h
  exacts [hx h, h0 h, h1 h]

/-- The structure map of a loop spectrum is applied pointwise along the loop,
`σ(t, ω)(s) = σ(t, ω(s))`. -/
theorem loopSpectrum_σ (L : LoopSpectrum X) (n : ℕ) (t : sphere 1) (ω : L.spectrum.X n) (s : I) :
    L.level (n + 1) (L.spectrum.σ n t ω) s = X.σ n t (L.level n ω s) :=
  L.level_σ n t ω s

/-- A naive suspension map sends the class of `x ∈ π_d(Xₑ)` to the class of
`suspMap x`, the suspension coordinate first. -/
theorem naiveSuspMap_clause {S : SuspSpectrum X} {k : ℤ} (m : NaiveSuspMap S k) (d e : ℕ)
    (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e) (hd' : ((d + 1 : ℕ) : ℤ) = 1 + k + e)
    (he' : (-(1 + k)).toNat + 2 ≤ e) (x : HomotopyGroup (Fin d) (X.X e) (X.base e)) :
    m.hom (levelClass X k hd he x) = levelClass S.spectrum (1 + k) hd' he'
      (transport ⟨S.level e, (S.level e).continuous⟩ (S.level_base e) (d + 1)
        (HomotopyGroup.suspMap x)) :=
  m.hom_levelClass d e hd he hd' he' x

/-- A naive loop map is invertible, `α⁻¹ ∘ α = id` on `π̂_k(ΩX)`. -/
theorem naiveLoopMap_hom_inv {L : LoopSpectrum X} {k : ℤ} (m : NaiveLoopMap L k) :
    m.iso.hom ≫ m.iso.inv = 𝟙 _ :=
  m.iso.hom_inv_id

/-- At `θ = id` the exponential law is the printed formula `a(f)(x)(k) = f(x ∧ k)`. -/
theorem smashCurryLaw_id {X K Z : PointedSSet.{u}} (m : SmashCurryLaw X K Z)
    (f : PointedSSet.smash.obj (X, K) ⟶ Z) (n : SimplexCategory) (x : X.right.obj (.op n))
    (k : K.right.obj (.op n)) :
    ((m.equiv f).right.app (.op n) x).1.app (.op n) (k, SSet.stdSimplex.objEquiv.symm (𝟙 n)) =
      (pushout.inl _ _ ≫ f.right).app (.op n) (x, k) := by
  rw [m.equiv_apply, op_id, Functor.map_id_apply]

end Rows

/-- Every set of a space with at most one point is closed. -/
theorem isClosed_of_subsingleton {A : Type u} [TopologicalSpace A] [Subsingleton A] (s : Set A) :
    IsClosed s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact isClosed_empty
  · convert isClosed_univ
    exact Set.eq_univ_of_forall fun b => Subsingleton.elim a b ▸ ha

/-- A space with at most one point is compactly generated. -/
theorem cg_of_subsingleton (A : Type u) [TopologicalSpace A] [Subsingleton A] :
    CompactlyGeneratedSpace A :=
  compactlyGeneratedSpace_of_isClosed fun s _ => isClosed_of_subsingleton s

/-- A space with at most one point is weak Hausdorff. -/
theorem wh_of_subsingleton (A : Type u) [TopologicalSpace A] [Subsingleton A] :
    WeakHausdorffSpace.{u} A :=
  ⟨fun _ _ => isClosed_of_subsingleton _⟩

/-- The suspension carrier of the point has one point. -/
instance subsingleton_suspCarrier : Subsingleton (SuspCarrier (PUnit.unit : PUnit.{u + 1})) :=
  ⟨fun x y => by
    induction x using Quot.ind
    induction y using Quot.ind
    exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩⟩

/-- The mapping cone of a map between points has one point. -/
instance subsingleton_mappingCone (f : C(PUnit.{u + 1}, PUnit.{u + 1})) :
    Subsingleton (ContinuousMap.ReducedCone f PUnit.unit) := by
  have h : ∀ z : unitInterval × PUnit.{u + 1} ⊕ PUnit.{u + 1},
      (Quot.mk _ z : ContinuousMap.ReducedCone f PUnit.unit) = Quot.mk _ (.inr PUnit.unit) := by
    rintro (⟨t, a⟩ | b)
    · exact Quot.sound (.inr (.inl ⟨rfl, rfl⟩))
    · rfl
  refine ⟨fun x y => ?_⟩
  induction x using Quot.ind
  induction y using Quot.ind
  exact (h _).trans (h _).symm

/-- The based loops of the point are one loop. -/
instance subsingleton_path : Subsingleton (Path (PUnit.unit : PUnit.{u + 1}) PUnit.unit) :=
  ⟨fun _ _ => Path.ext (funext fun _ => rfl)⟩

/-- The point spectrum: every level a point. -/
abbrev point : TopSpectrum.{u} where
  X _ := PUnit
  cg _ := cg_of_subsingleton _
  wh _ := wh_of_subsingleton _
  base _ := PUnit.unit
  σ _ _ _ := PUnit.unit
  kcont_σ _ := Continuous.continuousGeneratedBy continuous_const
  σ_infty _ _ := rfl
  σ_base _ _ := rfl

/-- The point spectrum is its own suspension spectrum. -/
def pointSusp : SuspSpectrum point.{u} where
  spectrum := point
  level _ :=
    letI : Unique (SuspCarrier (PUnit.unit : PUnit.{u + 1})) := uniqueOfSubsingleton (Quot.mk _
      (PUnit.unit, 0))
    Homeomorph.homeomorphOfUnique _ _
  level_base _ := rfl
  level_σ _ _ _ _ := rfl

/-- The point spectrum is its own loop spectrum. -/
def pointLoop : LoopSpectrum point.{u} where
  spectrum := point
  level _ := ⟨fun _ => Path.refl _, fun _ => PUnit.unit, fun _ => rfl,
    fun _ => Subsingleton.elim _ _⟩
  continuous_level _ := continuous_const
  kcont_level_symm _ := Continuous.continuousGeneratedBy continuous_const
  level_base _ := rfl
  level_σ _ _ _ _ := rfl

end CofiberSpectra.Sanity

namespace CofiberSpectra.Sanity

open CategoryTheory Limits

universe u

section Witnesses

variable (X : TopSpectrum.{u})

/-- Witness: the suspension spectrum `S¹ ∧ X` of a topological spectrum, level `n` the
suspension carrier `Xₙ × I` collapsed, with `σ(t, [x, s]) = [σ(t, x), s]`.
See more: Schwede, Symmetric spectra, p. 24 (levelwise suspension of a spectrum).
Catalogue: ht-con-suspension-homomorphism-on-naive-homotopy-groups. -/
def suspWitness : SuspSpectrum X :=
  SuspensionSpectrum.suspSpectrum X

/-- Witness: the loop spectrum `ΩX`, level `n` the based loops of `Xₙ` with the k-ified
compact-open topology, with `σ(t, ω)(s) = σ(t, ω(s))`.
See more: Schwede, Symmetric spectra, p. 24: ⸤(ΩX)n = Ω(Xn)⸥.
Catalogue: ht-con-loop-homomorphism-on-naive-homotopy-groups. -/
def loopWitness : LoopSpectrum X :=
  CofiberSpectra.loopSpectrum X

/-- Witness: the naive suspension map `π̂_k X → π̂_{1+k}(S¹ ∧ X)`, the colimit of the level maps
`[p] ↦ [suspMap p]`.
See more: Schwede, Symmetric spectra, p. 25 (the suspension map on naive homotopy groups, defined
as a colimit of the level maps).
Catalogue: ht-con-suspension-homomorphism-on-naive-homotopy-groups. -/
noncomputable def naiveSuspWitness (k : ℤ) : NaiveSuspMap (suspWitness X) k :=
  CofiberSpectra.naiveSuspMap (suspWitness X) k

/-- Witness, degenerate: the naive suspension map of the point spectrum. -/
noncomputable def naiveSuspPoint (k : ℤ) : NaiveSuspMap pointSusp.{u} k :=
  CofiberSpectra.naiveSuspMap pointSusp k

/-- Witness: the naive loop isomorphism `α : π̂_k(ΩX) ≅ π̂_{1+k} X`, the colimit of the level
maps `[f] ↦ [f̂]`, `f̂(s, t) = f(t)(s)`, with its inverse written out.
See more: Schwede, Symmetric spectra, equation (2.4), p. 25 (the loop map on naive homotopy
groups, defined as a colimit of the level maps).
Catalogue: ht-con-loop-homomorphism-on-naive-homotopy-groups. -/
noncomputable def naiveLoopWitness (k : ℤ) : NaiveLoopMap (loopWitness X) k :=
  CofiberSpectra.naiveLoopMap (loopWitness X) k

/-- Witness, degenerate: the naive loop isomorphism of the point spectrum. -/
noncomputable def naiveLoopPoint (k : ℤ) : NaiveLoopMap pointLoop.{u} k :=
  CofiberSpectra.naiveLoopMap pointLoop k

end Witnesses

/-- The simplicial exponential law, `a(f)(x)(k, θ) = f[x·θ, k]`, built by hand from the
pushout property of `X ∧ K`.
See more: Schwede, Symmetric spectra, Introduction, eq. (0.2), p. 7 (the exponential law, i.e. the
tensor–hom adjunction for based spaces).
Catalogue: ht-def-exponential-law-tensor-hom-adjunction-for-based-spaces. -/
noncomputable def smashCurryWitness (X K Z : PointedSSet.{u}) : SmashCurryLaw X K Z :=
  CofiberSpectra.smashCurryLaw X K Z

/-- First theorem at the witness, (2.3): the level loop map `π_d(ΩA) → π_{d+1}(A)` is a
bijection.
Catalogue: ht-con-loop-homomorphism-on-naive-homotopy-groups. -/
theorem loopMap_bijective (A : Type u) [TopologicalSpace A] (a : A) (d : ℕ) :
    Function.Bijective (HomotopyGroup.loopMap (x := a) (d := d)) :=
  LoopCurry.loopMapBijective A a d

/-- First theorem at the witness, (2.4): the naive loop map of `ΩX` is an isomorphism; it
after its inverse is the identity. -/
theorem naiveLoopWitness_inv_hom (X : TopSpectrum.{u}) (k : ℤ) :
    (naiveLoopWitness X k).iso.inv ≫ (naiveLoopWitness X k).iso.hom = 𝟙 _ :=
  (naiveLoopWitness X k).iso.inv_hom_id

/-- At the witness: the printed formula of (0.2), `a(f)(x)(k) = f(x ∧ k)`. -/
theorem smashCurryWitness_id (X K Z : PointedSSet.{u}) (f : PointedSSet.smash.obj (X, K) ⟶ Z)
    (n : SimplexCategory) (x : X.right.obj (.op n)) (k : K.right.obj (.op n)) :
    (((smashCurryWitness X K Z).equiv f).right.app (.op n) x).1.app (.op n)
        (k, SSet.stdSimplex.objEquiv.symm (𝟙 n)) =
      (pushout.inl _ _ ≫ f.right).app (.op n) (x, k) :=
  smashCurryLaw_id _ f n x k

/-- Separation at the witness: in `S¹ ∧ X`, the class of `(x, 1/2)` with `x` off the basepoint
is not the basepoint. -/
theorem suspWitness_ne_base (X : TopSpectrum.{u}) (n : ℕ) (x : X.X n) (hx : x ≠ X.base n) :
    (suspWitness X).level n (Quot.mk _ (x, ⟨1 / 2, by norm_num, by norm_num⟩)) ≠
      (suspWitness X).spectrum.base n :=
  suspSpectrum_level_ne_base _ n x hx _ (fun h => by
      have := congrArg Subtype.val h
      norm_num at this)
    (fun h => by
      have := congrArg Subtype.val h
      norm_num at this)

end CofiberSpectra.Sanity

namespace CofiberSpectra.Sanity

open CategoryTheory OnePoint

universe u

/-- The spectrum with every level the discrete two-point space `{false, true}`, based at
`false`, and constant structure maps. -/
def boolSpectrum : TopSpectrum.{u} where
  X _ := ULift.{u} Bool
  cg _ := compactlyGeneratedSpace_of_isClosed fun s _ => isClosed_discrete s
  wh _ := ⟨fun _ _ => isClosed_discrete _⟩
  base _ := ⟨false⟩
  σ _ _ _ := ⟨false⟩
  kcont_σ _ := Continuous.continuousGeneratedBy continuous_const
  σ_infty _ _ := rfl
  σ_base _ _ := rfl

/-- The point `1/2` of the unit interval. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Separation, closed: in every suspension spectrum of the two-point spectrum, the class of
`(true, 1/2)` in level `0` is not the basepoint. -/
theorem boolSusp_ne_base (S : SuspSpectrum boolSpectrum.{u}) :
    S.level 0 (Quot.mk _ (⟨true⟩, half)) ≠ S.spectrum.base 0 :=
  suspSpectrum_level_ne_base S 0 _ (by simp [boolSpectrum]) half
    (fun h => by
      have := congrArg Subtype.val h
      norm_num [half] at this)
    (fun h => by
      have := congrArg Subtype.val h
      norm_num [half] at this)

end CofiberSpectra.Sanity
