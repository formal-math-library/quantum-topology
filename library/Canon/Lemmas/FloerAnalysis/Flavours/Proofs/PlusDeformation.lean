/-
The counts of all multiplicities along a deformation of the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.CONT.ComplexStructurePath
import Canon.Lemmas.FloerAnalysis.CONT.Family.NearbyPullbacks
import Canon.Lemmas.FloerAnalysis.CONT.Family.PulledComplex
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DeformedProduct
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.CountRelation
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusTransport
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularContinuation

/-!
# Plus equivalence under diffeomorphisms

An orientation preserving diffeomorphism of pointed diagrams gives a deformation of the complex
structure with ends biholomorphic to the two diagrams.  Suppose that for each multiplicity `N` the
paths pulled back from nearby parameters to a regular path eventually have its counts up to `N`.
Then the counts at nearby parameters are equivalent up to `N`, hence, as the line is connected,
at all parameters, and the two diagrams are plus equivalent (Ozsváth and Szabó, Holomorphic
disks, p.50).  The neighbourhood may depend on `N`.  All bijections of generators are those of
the diffeomorphism, which keep relative degrees, so this holds on each set of generators closed
under classes and its image.
The same argument carries any relation of counts that holds between counts agreeing up to a
multiplicity that does not vary along the deformation.  Only a domain antichain on the set is
used, so admissibility for one `Spin^c` structure suffices.

## Main definitions

* `FloerAnalysis.FlavourLevels.HasPlusPersistence`: the counts up to each multiplicity persist.
* `FloerAnalysis.FlavourLevels.IsImageSet f S S'`: the map `f` carries the tuples of `S` to those
  of `S'`.
* `FloerAnalysis.FlavourLevels.IsStepRelation ρ N Good`: what the argument uses of a relation.

## Main results

* `FloerAnalysis.FlavourLevels.IsStepRelation.rel_diagramAt`: along a deformation.
* `FloerAnalysis.FlavourLevels.IsStepRelation.holdsAtRegularPaths_of_isPointedDiffeomorphism`:
  a set of generators and its image, for any such relation.
* `FloerAnalysis.FlavourLevels.HasDomainAntichain.pushforward`: diffeomorphisms keep antichains.
* `FloerAnalysis.FlavourLevels.arePlusEquivalentOn_of_isPointedDiffeomorphism_of_antichain`: a
  set of generators with a domain antichain and its image.
* `FloerAnalysis.FlavourLevels.arePlusEquivalentOn_of_isPointedDiffeomorphism`: admissible
  diagrams.
* `FloerAnalysis.FlavourLevels.arePlusEquivalent_of_isPointedDiffeomorphism`:
  diffeomorphic diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.CurveFamily
  FloerAnalysis.SymFamily

noncomputable section

namespace FloerAnalysis.FlavourLevels

/-- For each multiplicity `N`, the paths near a regular path of a diagram with one basepoint that
are pulled back from nearby parameters of a deformation eventually have its counts up to `N`
between the generators of a set with a domain antichain. -/
def HasPlusPersistence : Prop :=
  ∀ (D₀ : PointedDiagram), D₀.k = 1 →
    ∀ (S' : Type) [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
      (F : Beltrami.Deformation D₀.Surface S') (A₀ : AnalyticData D₀) (t₀ : ℝ)
      (J₀ : PlusPath (F.diagramAt t₀)), IsPlusRegular (F.dataAt A₀ t₀) J₀ →
      ∀ (τ : ℝ → ℝ)
        (Φ : ∀ a, SymmetricProductSpace (F.At t₀) D₀.d ≃ₘ^∞⟮𝓘(ℝ, Fin D₀.d → ℂ),
          𝓘(ℝ, Fin D₀.d → ℂ)⟯ SymmetricProductSpace (F.At (τ a)) D₀.d)
        (W : Set (SymmetricProductSpace (F.At t₀) D₀.d)),
        W ⊆ (F.dataAt A₀ t₀).nearDiagonal →
        (∀ a, ∀ p : Fin D₀.d → F.At t₀, SymmetricProductSpace.mk p ∉ W →
          Φ a (SymmetricProductSpace.mk p) =
            SymmetricProductSpace.mk fun k => F.identify t₀ (τ a) (p k)) →
        IsTrivialisedFamily (T := fun a => F.At (τ a))
          (fun a => F.identify t₀ (τ a)) Φ (F.dataAt A₀ t₀).metric
          (fun a => (F.dataAt A₀ (τ a)).metric) univ t₀ W →
        ∀ S, HasDomainAntichain (F.diagramAt t₀) S →
        ∀ N : ℕ, ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ m x y, x.1 ∈ S → y.1 ∈ S →
          ∀ n : ℤ, 0 ≤ n → n ≤ N →
          plusCount (F.diagramAt t₀) m q.2 x y n = plusCount (F.diagramAt t₀) m J₀ x y n

variable {D : PointedDiagram}

/-- The map `f` carries the tuples of the generators in `S` to those of the generators in `S'`,
and the others to the others. -/
def IsImageSet {D D' : PointedDiagram} (f : D.Surface → D'.Surface) (S : Set D.Generator)
    (S' : Set D'.Generator) : Prop :=
  ∀ (h : D'.d = D.d) (x : D.Generator) (y : D'.Generator) (q : Fin D.d → D.Surface),
    x.1 = SymmetricProductSpace.mk q →
      y.1 = SymmetricProductSpace.mk (fun i => f (q (Fin.cast h i))) → (x ∈ S ↔ y ∈ S')

/-- A diffeomorphism of the symmetric products that is entrywise `h` on the tori and homotopic to
it on discs carries the counts of a path to those of the path it is carried to, on every set of
generators and its image. -/
theorem setCount_pushforward_eq {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [RiemannSurface T] [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
    (hh : IsOrientationPreservingOn h univ)
    {Φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
      𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace T D.d}
    (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
    (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
    (hΦ : ∀ (x y : D.Generator)
      (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y u →
        ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
          ((symmetricMap h).comp u)
          (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
            (torus (range ∘ (D.pushforward h hh).upper))
            (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))
    {J : PlusPath D} {J' : PlusPath (D.pushforward h hh)} (hJ : Intertwines Φ J J')
    {S : Set D.Generator} {S' : Set (D.pushforward h hh).Generator}
    (hS : ∀ x, x ∈ S ↔ D.pushGenerator h hh x ∈ S') (m : Fin D.k) (x y : S) (n : ℤ) :
    setCount (D.pushforward h hh) m J' S' ((D.pushGenerator h hh).subtypeEquiv hS x)
      ((D.pushGenerator h hh).subtypeEquiv hS y) n = setCount D m J S x y n := by
  have hmatch := D.matchesDisks_pushforward_of_intertwines h hh hA hB hΦ hJ
  rw [setCount, setCount, DiscLevels.count, DiscLevels.count, levelCount, levelCount]
  refine if_congr Iff.rfl rfl ?_
  exact ComplexTransport.diskCount_eq_of_matchesDisks (g := D.pushGenerator h hh) hmatch x.1 y.1
    fun φ => and_congr (forall_congr' fun μ => imp_congr ((hmatch x.1 y.1 φ).1 μ) Iff.rfl)
      (forall_congr' fun k => iff_congr
        (D.isClassMultiplicity_pushClass_iff h hh x.1.1 y.1.1 φ (D.w m) k) Iff.rfl)

section Pushforward

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
  (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) (hh : IsOrientationPreservingOn h univ)

/-- Points off the circles go to points off the image circles. -/
theorem mem_offCurves_pushforward {q : D.Surface}
    (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    h q ∈ offCurves (range ∘ (D.pushforward h hh).lower) (range ∘ (D.pushforward h hh).upper) := by
  have e : ∀ c : Fin D.d → Circle → D.Surface,
      (range ∘ fun i => h ∘ c i) = fun k => h.toHomeomorph '' (range ∘ c) k := fun c =>
    funext fun k => range_comp h (c k)
  show h q ∈ offCurves (range ∘ fun i => h ∘ D.lower i) (range ∘ fun i => h ∘ D.upper i)
  rw [e, e, FloerAnalysis.offCurves_image]
  exact mem_image_of_mem _ hq

/-- A domain of an image class gives one of the class. -/
theorem isDomain_comp_of_pushClass {x y : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y} {f : T → ℤ}
    (hf : IsDomain (range ∘ (D.pushforward h hh).lower) (range ∘ (D.pushforward h hh).upper)
      (D.pushClass h hh x y φ) f) :
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (f ∘ h) := fun q hq n =>
  (D.isClassMultiplicity_pushClass_iff h hh x y φ q n).symm.trans
    (hf (h q) (mem_offCurves_pushforward h hh hq) n)

/-- A diffeomorphism carries a domain antichain to one on the image set. -/
theorem HasDomainAntichain.pushforward {S : Set D.Generator}
    {S' : Set (D.pushforward h hh).Generator} (hS : ∀ x, x ∈ S ↔ D.pushGenerator h hh x ∈ S')
    (H : HasDomainAntichain D S) : HasDomainAntichain (D.pushforward h hh) S' := by
  intro x' hx y' hy φ φ' f f' μ hμ hμ' hf hf' hw hle q hq
  obtain ⟨x, rfl⟩ := (D.pushGenerator h hh).surjective x'
  obtain ⟨y, rfl⟩ := (D.pushGenerator h hh).surjective y'
  obtain ⟨φ, rfl⟩ := (D.pushClass h hh x.1 y.1).surjective φ
  obtain ⟨φ', rfl⟩ := (D.pushClass h hh x.1 y.1).surjective φ'
  obtain ⟨p, rfl⟩ := h.surjective q
  refine H x ((hS x).2 hx) y ((hS y).2 hy) φ φ' _ _ μ
    ((D.isMaslovIndex_pushClass_iff h hh x y φ μ).1 hμ)
    ((D.isMaslovIndex_pushClass_iff h hh x y φ' μ).1 hμ') (isDomain_comp_of_pushClass h hh hf)
    (isDomain_comp_of_pushClass h hh hf') hw
    (fun p hp => hle _ (mem_offCurves_pushforward h hh hp)) p fun hp => hq ?_
  rcases hp with hp | hp <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp
  exacts [Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩), Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)]

end Pushforward

section Deformation

variable {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  (F : Beltrami.Deformation D.Surface S')

/-- The generators at the parameter `t` with the tuples of those in `V`. -/
def deformedSet (V : Set D.Generator) (t : ℝ) : Set (F.diagramAt t).Generator :=
  {y | symmetricMap (F.toBase t) y.1 ∈ Subtype.val '' V}

/-- The identity between two parameters carries a deformed set to the deformed set. -/
theorem mem_deformedSet_iff (V : Set D.Generator) (t t' : ℝ) (x : (F.diagramAt t).Generator) :
    x ∈ deformedSet F V t ↔ (F.diagramAt t).pushGenerator (F.identify t t')
      (F.isOrientationPreservingOn_identify t t') x ∈ deformedSet F V t' := by
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
  show symmetricMap (F.toBase t) x.1 ∈ Subtype.val '' V ↔
    symmetricMap (F.toBase t') (symmetricMap (F.identify t t') x.1) ∈ Subtype.val '' V
  rw [← hq, symmetricMap_mk, symmetricMap_mk, symmetricMap_mk]
  rfl

/-- A set and its deformed set correspond under the diffeomorphism to the parameter. -/
theorem mem_iff_pushGenerator_mem_deformedSet (V : Set D.Generator) (t : ℝ) (z : D.Generator) :
    z ∈ V ↔ D.pushGenerator (F.toBase t).symm (F.isOrientationPreservingOn_fromBase t) z ∈
      deformedSet F V t := by
  show _ ↔ symmetricHomeomorph (F.toBase t) ((symmetricHomeomorph (F.toBase t)).symm z.1) ∈
    Subtype.val '' V
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.val_injective.mem_set_image.symm

/-- Deformed sets of a set with a domain antichain have one. -/
theorem hasDomainAntichain_deformedSet {V : Set D.Generator} (hanti : HasDomainAntichain D V)
    (t : ℝ) : HasDomainAntichain (F.diagramAt t) (deformedSet F V t) :=
  hanti.pushforward _ (F.isOrientationPreservingOn_fromBase t)
    (mem_iff_pushGenerator_mem_deformedSet F V t)

/-- Deformed sets of a set closed under classes are closed. -/
theorem isClassClosed_deformedSet {V : Set D.Generator} (hV : IsClassClosed D V) (t : ℝ) :
    IsClassClosed (F.diagramAt t) (deformedSet F V t) := by
  intro x y ⟨φ⟩
  obtain ⟨x₀, rfl⟩ := (D.pushGenerator (F.toBase t).symm
    (F.isOrientationPreservingOn_fromBase t)).surjective x
  obtain ⟨y₀, rfl⟩ := (D.pushGenerator (F.toBase t).symm
    (F.isOrientationPreservingOn_fromBase t)).surjective y
  rw [← mem_iff_pushGenerator_mem_deformedSet F V t,
    ← mem_iff_pushGenerator_mem_deformedSet F V t]
  exact hV x₀ y₀ ⟨(D.pushClass (F.toBase t).symm (F.isOrientationPreservingOn_fromBase t)
    x₀.1 y₀.1).symm φ⟩

variable (hper : HasPlusPersistence) (hk : D.k = 1)
include hper hk

/-- **Locally one system of counts.**  Near a parameter with a regular path every parameter has
a regular path with the counts of the first up to `N` on the deformed sets, under a bijection that
keeps the degrees. -/
theorem eventually_exists_setCount_eq (A₀ : AnalyticData D) {t₀ : ℝ}
    {J₀ : PlusPath (F.diagramAt t₀)} (hJ₀ : IsPlusRegular (F.dataAt A₀ t₀) J₀)
    {V : Set D.Generator} (hanti : HasDomainAntichain D V) (m : Fin D.k) (N : ℕ) :
    ∀ᶠ t in 𝓝 t₀, ∃ J, IsPlusRegular (F.dataAt A₀ t) J ∧
      ∃ e : deformedSet F V t₀ ≃ deformedSet F V t,
        (∀ x y d, setDegree (F.diagramAt t) (deformedSet F V t) (e x) (e y) d ↔
          setDegree (F.diagramAt t₀) (deformedSet F V t₀) x y d) ∧ ∀ x y (n : ℤ), 0 ≤ n → n ≤ N →
        setCount (F.diagramAt t) m J (deformedSet F V t) (e x) (e y) n =
          setCount (F.diagramAt t₀) m J₀ (deformedSet F V t₀) x y n := by
  obtain ⟨ε, τ, W, Φ, hε, -, hτ, hW, hWV, hid, hcont, hbase, hmk, h₀, hsmooth⟩ :=
    F.exists_product_family (d := D.d) t₀ (F.dataAt A₀ t₀).isOpen_nearDiagonal
      (F.dataAt A₀ t₀).diagonal_subset
  have hτ₀ : τ t₀ = t₀ := hτ t₀ (Metric.mem_ball_self hε)
  have hcount := hper D hk S' F A₀ t₀ J₀ hJ₀ τ Φ W hWV hid
    (F.isTrivialisedFamily A₀ Φ hW hτ₀ hid hbase hmk hsmooth) _
    (hasDomainAntichain_deformedSet F hanti t₀) N
  have h := F.eventually_exists_generic_pullback A₀ hW hWV hτ₀ hid hcont hbase h₀ hsmooth hJ₀.1
    (fun t => IsPlusRegular (D := F.diagramAt t) (F.dataAt A₀ t))
    (fun t => holdsForGenericPath_isPlusRegular _)
    (Q := fun q => ∀ m x y, x.1 ∈ deformedSet F V t₀ → y.1 ∈ deformedSet F V t₀ →
      ∀ n : ℤ, 0 ≤ n → n ≤ N →
      plusCount (F.diagramAt t₀) m q x y n = plusCount (F.diagramAt t₀) m J₀ x y n)
    ((Filter.eventually_inf_principal.1 hcount).mono fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩)
  filter_upwards [h, Metric.ball_mem_nhds t₀ hε] with a ⟨K, _, hK, heq, htori, hhom⟩ hab
  have key : ∃ J, IsPlusRegular (F.dataAt A₀ (τ a)) J ∧
      ∃ e : deformedSet F V t₀ ≃ deformedSet F V (τ a),
        (∀ x y d, setDegree (F.diagramAt (τ a)) (deformedSet F V (τ a)) (e x) (e y) d ↔
          setDegree (F.diagramAt t₀) (deformedSet F V t₀) x y d) ∧ ∀ x y (n : ℤ), 0 ≤ n → n ≤ N →
        setCount (F.diagramAt (τ a)) m J (deformedSet F V (τ a)) (e x) (e y) n =
          setCount (F.diagramAt t₀) m J₀ (deformedSet F V t₀) x y n :=
    ⟨K, hK, ((F.diagramAt t₀).pushGenerator (F.identify t₀ (τ a))
        (F.isOrientationPreservingOn_identify t₀ (τ a))).subtypeEquiv
          (mem_deformedSet_iff F V t₀ (τ a)),
      fun x y => (F.diagramAt t₀).hasDegreeDifference_pushforward_iff (F.identify t₀ (τ a))
        (F.isOrientationPreservingOn_identify t₀ (τ a)) x.1 y.1,
      fun x y n h0 hn => (setCount_pushforward_eq (D := F.diagramAt t₀) (F.identify t₀ (τ a))
      (F.isOrientationPreservingOn_identify t₀ (τ a))
      (fun s hs => htori s (Or.inl hs)) (fun s hs => htori s (Or.inr hs)) hhom
      (intertwines_pullbackPath (Φ a) K) (mem_deformedSet_iff F V t₀ (τ a)) m x y n).trans
        (heq m ⟨x.1, trivial⟩ ⟨y.1, trivial⟩ x.2 y.2 n h0 hn)⟩
  rwa [hτ a hab] at key

end Deformation

/-- What the argument along a deformation uses of a relation of counts: on good diagrams and sets
it is reflexive and holds between counts that agree up to `N`, good sets have domain antichains and
deformations keep goodness. -/
structure IsStepRelation (ρ : CountRelation) (N : ℕ)
    (Good : ∀ D : PointedDiagram, Set D.Generator → Prop) : Prop where
  /-- The relation is symmetric and transitive. -/
  isCountRelation : IsCountRelation ρ
  /-- Independence of data and path. -/
  refl : ∀ {D : PointedDiagram} {S : Set D.Generator}, Good D S → HoldsAtRegularPaths ρ D S D S
  /-- Counts that agree up to `N` under a bijection that keeps the degrees are related. -/
  of_eq : ∀ {D D' : PointedDiagram} {S : Set D.Generator} {S' : Set D'.Generator}, Good D S →
    Good D' S' → ∀ {A : AnalyticData D} {A' : AnalyticData D'} {J : PlusPath D}
      {J' : PlusPath D'}, IsPlusRegular A J → IsPlusRegular A' J' → ∀ (e : S ≃ S') (m : Fin D.k)
      (m' : Fin D'.k), (∀ x y d, setDegree D' S' (e x) (e y) d ↔ setDegree D S x y d) →
      (∀ x y (n : ℤ), 0 ≤ n → n ≤ N →
        setCount D' m' J' S' (e x) (e y) n = setCount D m J S x y n) →
      ρ S S' (setDegree D S) (setDegree D' S') (setCount D m J S) (setCount D' m' J' S')
  /-- Good sets have domain antichains. -/
  antichain : ∀ {D : PointedDiagram} {S : Set D.Generator}, Good D S → HasDomainAntichain D S
  /-- Deformations keep goodness. -/
  deformed : ∀ {D : PointedDiagram} {S : Set D.Generator}, Good D S → ∀ {T : Type}
    [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
    (F : Beltrami.Deformation D.Surface T) (t : ℝ), Good (F.diagramAt t) (deformedSet F S t)

variable (hper : HasPlusPersistence) (hk : D.k = 1)
include hper hk

/-- **Along a deformation** the counts at any two parameters are related on the deformed sets. -/
theorem IsStepRelation.rel_diagramAt {ρ : CountRelation} {N : ℕ}
    {Good : ∀ D : PointedDiagram, Set D.Generator → Prop} (hρ : IsStepRelation ρ N Good)
    {V : Set D.Generator} (hV : Good D V) {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] (F : Beltrami.Deformation D.Surface S') (A₀ : AnalyticData D) (t t' : ℝ) :
    HoldsAtRegularPaths ρ (F.diagramAt t) (deformedSet F V t) (F.diagramAt t')
      (deformedSet F V t') := by
  let R : ℝ → ℝ → Prop := fun s s' => HoldsAtRegularPaths ρ (F.diagramAt s) (deformedSet F V s)
    (F.diagramAt s') (deformedSet F V s')
  have hkt : ∀ s, 0 < (F.diagramAt s).k := fun s => by
    rw [show (F.diagramAt s).k = D.k from rfl, hk]; exact one_pos
  have hself : ∀ s, R s s := fun s => hρ.refl (hρ.deformed hV F s)
  have hnear : ∀ s, ∀ᶠ s' in 𝓝 s, R s s' := fun s => by
    obtain ⟨L, hL⟩ := exists_isPlusRegular (F.dataAt A₀ s)
    let m₀ : Fin D.k := ⟨0, by omega⟩
    filter_upwards [eventually_exists_setCount_eq F hper hk A₀ hL (hρ.antichain hV) m₀ N] with s'
      ⟨L', hL', e, hd, he⟩
    exact .of_paths hρ.isCountRelation hL hL' (hself s) (hself s')
      (hρ.of_eq (hρ.deformed hV F s) (hρ.deformed hV F s') hL hL' e m₀ m₀ hd he)
  have huniv : {s | R t s} = univ := IsClopen.eq_univ ⟨⟨?_⟩, ?_⟩ ⟨t, hself t⟩
  · exact huniv.symm.subset (mem_univ t')
  · refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [hnear s] with s' hs' h
    exact hs (h.trans hρ.isCountRelation (hkt s') (hs'.symm hρ.isCountRelation))
  · exact isOpen_iff_mem_nhds.2 fun s hs =>
      (hnear s).mono fun s' h => hs.trans hρ.isCountRelation (hkt s) h

/-- **A diffeomorphism of diagrams with one basepoint gives the relation** on a good set of
generators and its image. -/
theorem IsStepRelation.holdsAtRegularPaths_of_isPointedDiffeomorphism {ρ : CountRelation} {N : ℕ}
    {Good : ∀ D : PointedDiagram, Set D.Generator → Prop} (hρ : IsStepRelation ρ N Good)
    {D' : PointedDiagram} (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (he : D.IsPointedDiffeomorphism D' e) {V : Set D.Generator} {V' : Set D'.Generator}
    (hV : Good D V) (hV' : Good D' V') (himg : IsImageSet e V V') :
    HoldsAtRegularPaths ρ D V D' V' := by
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D
  set F := Beltrami.Deformation.ofDiffeomorph e he.1 with hF
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, hw₀⟩ := F.exists_biholomorph_diagramAt_zero
    (show F.weight 0 = 0 from Real.smoothTransition.zero)
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, hw₁⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one e he
    (show (Beltrami.Deformation.ofDiffeomorph e he.1).weight 1 = 1 from Real.smoothTransition.one)
  have hkt : ∀ t, 0 < (F.diagramAt t).k := fun t => by
    rw [show (F.diagramAt t).k = D.k from rfl, hk]; exact one_pos
  have e₀ : HoldsAtRegularPaths ρ (F.diagramAt 0) (deformedSet F V 0) D V := by
    refine holdsAtRegularPaths_of_biholomorphism hρ.isCountRelation
      (fun hK hK' g m m' hd h => hρ.of_eq (hρ.deformed hV F 0) hV hK hK' g m m' hd fun x y n _ _ =>
        h x y n)
      (hρ.refl (hρ.deformed hV F 0)) (hρ.refl hV) hl₀ hu₀ hw₀ hk fun h x y q hx hy => ?_
    have hb : symmetricMap (F.toBase 0) x.1 = y.1 := by
      rw [hx, hy, symmetricMap_mk]
      exact congrArg SymmetricProductSpace.mk (funext fun i => (hσ₀ (q i)).symm)
    show symmetricMap (F.toBase 0) x.1 ∈ Subtype.val '' V ↔ _
    rw [hb]
    exact Subtype.val_injective.mem_set_image
  have e₁ : HoldsAtRegularPaths ρ (F.diagramAt 1) (deformedSet F V 1) D' V' := by
    refine holdsAtRegularPaths_of_biholomorphism hρ.isCountRelation
      (fun hK hK' g m m' hd h => hρ.of_eq (hρ.deformed hV F 1) hV' hK hK' g m m' hd fun x y n _ _ =>
        h x y n)
      (hρ.refl (hρ.deformed hV F 1)) (hρ.refl hV') hl₁ hu₁ hw₁ hk
      fun h x y q hx hy => ?_
    obtain ⟨x₀, rfl⟩ := (D.pushGenerator (F.toBase 1).symm
      (F.isOrientationPreservingOn_fromBase 1)).surjective x
    have hb : symmetricMap (F.toBase 1) (symmetricMap (F.toBase 1).symm x₀.1) = x₀.1 :=
      (symmetricHomeomorph (F.toBase 1)).apply_symm_apply x₀.1
    show symmetricMap (F.toBase 1) (symmetricMap (F.toBase 1).symm x₀.1) ∈ Subtype.val '' V ↔ _
    rw [hb, Subtype.val_injective.mem_set_image]
    refine himg h x₀ y (fun i => F.toBase 1 (q i)) ?_ (hy.trans ?_)
    · rw [← hb]
      exact (congrArg (symmetricMap (F.toBase 1)) hx).trans (symmetricMap_mk _ _)
    · exact congrArg SymmetricProductSpace.mk (funext fun i => hσ₁ _)
  exact ((e₀.symm hρ.isCountRelation).trans hρ.isCountRelation (hkt 0)
    (hρ.rel_diagramAt hper hk hV F A₀ 0 1)).trans hρ.isCountRelation (hkt 1) e₁

omit hper hk in
/-- Equivalence up to `N` by maps that pass degrees is such a relation on diagrams with one
basepoint and sets closed under classes with a domain antichain. -/
theorem isStepRelation_areDegreeEquivalentUpTo (N : ℕ) :
    IsStepRelation (fun _ _ => AreDegreeEquivalentUpTo N) N
      fun D S => D.k = 1 ∧ HasDomainAntichain D S ∧ IsClassClosed D S where
  isCountRelation := isCountRelation_areDegreeEquivalentUpTo N
  refl h := arePlusEquivalentOn_iff_holdsAtRegularPaths.1
    (arePlusEquivalentOn_refl h.1 h.2.2 h.2.1) N
  of_eq {D D' S S'} _ _ {A A' J J'} _ _ g m m' hd h := by
    have := D.finite_generator
    have := D'.finite_generator
    exact .of_eq g hd h
  antichain h := h.2.1
  deformed {D S} h {T} _ _ _ F t :=
    ⟨h.1, hasDomainAntichain_deformedSet F h.2.1 t, isClassClosed_deformedSet F h.2.2 t⟩

/-- **A diffeomorphism of diagrams with one basepoint gives plus equivalence** on a set of
generators closed under classes and its image, both with a domain antichain. -/
theorem arePlusEquivalentOn_of_isPointedDiffeomorphism_of_antichain {D' : PointedDiagram}
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : D.IsPointedDiffeomorphism D' e)
    {V : Set D.Generator} {V' : Set D'.Generator} (hV : IsClassClosed D V)
    (hV' : IsClassClosed D' V') (himg : IsImageSet e V V') (hanti : HasDomainAntichain D V)
    (hanti' : HasDomainAntichain D' V') : ArePlusEquivalentOn D V D' V' := by
  obtain ⟨σ, -, -, -, hw⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one e he
    (show (Beltrami.Deformation.ofDiffeomorph e he.1).weight 1 = 1 from Real.smoothTransition.one)
  exact arePlusEquivalentOn_iff_holdsAtRegularPaths.2 fun N =>
    (isStepRelation_areDegreeEquivalentUpTo N).holdsAtRegularPaths_of_isPointedDiffeomorphism hper
      hk e he ⟨hk, hanti, hV⟩ ⟨(k_eq_of_image_range_eq σ.injective hw).trans hk, hanti', hV'⟩ himg

variable (hD : D.IsAdmissible)
include hD

/-- **A diffeomorphism of admissible diagrams with one basepoint gives plus equivalence** on a set
of generators closed under classes and its image. -/
theorem arePlusEquivalentOn_of_isPointedDiffeomorphism {D' : PointedDiagram}
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : D.IsPointedDiffeomorphism D' e)
    {V : Set D.Generator} {V' : Set D'.Generator} (hV : IsClassClosed D V)
    (hV' : IsClassClosed D' V') (himg : IsImageSet e V V') :
    ArePlusEquivalentOn D V D' V' := by
  obtain ⟨σ, -, hl, hu, hw⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one e he
    (show (Beltrami.Deformation.ofDiffeomorph e he.1).weight 1 = 1 from Real.smoothTransition.one)
  exact arePlusEquivalentOn_of_isPointedDiffeomorphism_of_antichain hper hk e he hV hV' himg
    (hasDomainAntichain_of_isAdmissible hD V) (hasDomainAntichain_of_isAdmissible
      (Transport.isAdmissible_map hl hu hw
        ((Beltrami.Deformation.ofDiffeomorph e he.1).isAdmissible_diagramAt hD 1)) V')

/-- **Diffeomorphic diagrams with one basepoint are plus equivalent.** -/
theorem arePlusEquivalent_of_isPointedDiffeomorphism {D' : PointedDiagram}
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : D.IsPointedDiffeomorphism D' e) :
    ArePlusEquivalent D D' :=
  arePlusEquivalentOn_of_isPointedDiffeomorphism hper hk hD e he (isClassClosed_univ D)
    (isClassClosed_univ D') fun _ _ _ _ _ _ => iff_of_true trivial trivial

end FloerAnalysis.FlavourLevels
