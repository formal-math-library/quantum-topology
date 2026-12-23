/-
The laws of the disjoint union of extended surfaces with parametrised boundary.
-/
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.FurtherTheory.Bordism.ParametrizedMorphismLaws
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferentiable
import Canon.FurtherNotions.SurfaceUnion.Morphism

/-!
# The laws of the disjoint union of extended surfaces with parametrised boundary

The disjoint union of surfaces with parametrised boundary circles and of their morphisms is an
operation on the category of these surfaces: it respects identities and composites.  For the
integers of the composites this is the additivity of the Maslov index on direct sums.  Up to
canonical morphisms it is commutative and associative, and the surfaces without points are its
units.

## Main definitions

* `FurtherNotions.ParametrizedSum.IsStrict f`: the morphism `f` has the integer `0` and carries the
  Lagrangian subspace onto the Lagrangian subspace.
* `FurtherNotions.ParametrizedSum.identify P`: the identification of a disjoint union with
  `surfaceSum S T`.
* `FurtherNotions.ParametrizedSum.exchange S T`, `reassociate S T U`, `dropLeft E S`: the canonical
  morphisms of disjoint unions.

## Main results

* `FurtherNotions.ParametrizedSum.comp_sum_comp`, `id_sum_id`: the disjoint union of morphisms respects
  composites and identities.
* `FurtherNotions.ParametrizedSum.nonempty_union_iff`: a surface is a disjoint union of `S` and `T`
  exactly when it is identified with `surfaceSum S T`.
* `FurtherNotions.ParametrizedSum.exchange_comp_sum`, `reassociate_comp_sum`, `dropLeft_comp_sum`: the
  canonical morphisms are natural.
* `FurtherNotions.ParametrizedSum.pentagon`, `hexagon`, `triangle`: they are coherent.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB BordismB.ParametrizedSurface Metric Set
open FurtherTheory.ParametrizedMorphism

noncomputable section

namespace FurtherNotions.ParametrizedSum

variable {S T U S' T' U' S'' T'' : ParametrizedSurface}

/-! ### Composition -/

/-- A morphism is represented by every homeomorphism which agrees with a representative. -/
theorem rep_congr {f : Morphism S T} {h h' : S.surface.carrier ≃ₜ T.surface.carrier}
    (hf : f.IsRepresentedBy h) (e : ∀ x, h x = h' x) : f.IsRepresentedBy h' :=
  Homeomorph.ext e ▸ hf

/-- The disjoint union of two morphisms, read through two given disjoint unions, is represented by
the representatives side by side. -/
theorem morphism_rep (P : Union S T U) (P' : Union S' T' U') {f : Morphism S S'}
    {g : Morphism T T'} {h : S.surface.carrier ≃ₜ S'.surface.carrier}
    {k : T.surface.carrier ≃ₜ T'.surface.carrier} (hf : f.IsRepresentedBy h)
    (hg : g.IsRepresentedBy k) :
    (P.morphism P' f g).IsRepresentedBy (Union.homeoMap P P' h k) := by
  obtain ⟨hh, eh⟩ := hf
  obtain ⟨hk, ek⟩ := hg
  refine ⟨Union.isDiscHomeo_homeoMap P P' hh hk, ?_⟩
  simp only [Union.morphism]
  rw [← eh, ← ek]
  rfl

/-- The disjoint union of two morphisms is represented by the representatives side by side. -/
theorem sum_rep {f : Morphism S S'} {g : Morphism T T'}
    {h : S.surface.carrier ≃ₜ S'.surface.carrier} {k : T.surface.carrier ≃ₜ T'.surface.carrier}
    (hf : f.IsRepresentedBy h) (hg : g.IsRepresentedBy k) :
    (morphismSum f g).IsRepresentedBy (h.sumCongr k) :=
  rep_congr (morphism_rep (surfaceSumUnion S T) (surfaceSumUnion S' T') hf hg) fun _ => rfl

/-- The intersection form of a disjoint union is the orthogonal sum of the two forms. -/
theorem form_sum (S T : ParametrizedSurface) :
    (surfaceSum S T).form = singularCohomologyB.sumForm S.form T.form :=
  (surfaceSum S T).form_eq (S.isLagrangian.choose_spec.1.sum T.isLagrangian.choose_spec.1)

/-- The Maslov index of direct sums of subspaces is the sum of the two Maslov indices. -/
theorem maslovIndexB_sumLagrangian
    (A B C : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (A' B' C' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)) :
    (surfaceSum S T).form.maslovIndexB (sumLagrangian A A') (sumLagrangian B B')
        (sumLagrangian C C') =
      S.form.maslovIndexB A B C + T.form.maslovIndexB A' B' C' := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) S.surface.carrier
  have : FiniteDimensional ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) T.surface.carrier
  rw [form_sum]
  exact maslovIndex_sumForm_sumLagrangian _ _ _ _ _ _ _ _

/-- Pull-backs of direct sums of subspaces along two homeomorphisms side by side. -/
theorem sumLagrangian_comap_sumCongr (h : S.surface.carrier ≃ₜ S'.surface.carrier)
    (k : T.surface.carrier ≃ₜ T'.surface.carrier)
    (A : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (A' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)) :
    (sumLagrangian A A').comap (singularCohomologyB.map ℝ ℝ 1
        (⟨Sum.map h k, h.continuous.sumMap k.continuous⟩ :
          C((S.surface.sum T.surface).carrier, (S'.surface.sum T'.surface).carrier))) =
      sumLagrangian
        (A.comap (singularCohomologyB.map ℝ ℝ 1 (h : C(S.surface.carrier, S'.surface.carrier))))
        (A'.comap (singularCohomologyB.map ℝ ℝ 1
          (k : C(T.surface.carrier, T'.surface.carrier)))) := by
  simp only [sumLagrangian, Submodule.comap_inf, ← Submodule.comap_comp,
    ← singularCohomologyB.map_comp]
  rfl

/-- The disjoint union of two morphisms carries direct sums of subspaces summand by summand. -/
theorem sum_push (f : Morphism S S') (g : Morphism T T')
    (A : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (A' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)) :
    (morphismSum f g).push (sumLagrangian A A') = sumLagrangian (f.push A) (g.push A') := by
  obtain ⟨h, hf⟩ := exists_rep f
  obtain ⟨k, hg⟩ := exists_rep g
  rw [push_eq_comap hf, push_eq_comap hg]
  exact (push_eq_comap (sum_rep hf hg) _).trans (sumLagrangian_comap_sumCongr h k A A')

/-- **The disjoint union of morphisms respects composition**: the correction terms of two
composites add up to the correction term of the disjoint unions. -/
theorem comp_sum_comp (f' : Morphism S' S'') (f : Morphism S S') (g' : Morphism T' T'')
    (g : Morphism T T') :
    morphismSum (f'.comp f) (g'.comp g) = (morphismSum f' g').comp (morphismSum f g) := by
  obtain ⟨h, hf⟩ := exists_rep f
  obtain ⟨k, hg⟩ := exists_rep g
  obtain ⟨h', hf'⟩ := exists_rep f'
  obtain ⟨k', hg'⟩ := exists_rep g'
  refine eq_of_rep (_root_.Equiv.ext fun i => by cases i <;> rfl)
    (sum_rep (comp_rep hf' hf) (comp_rep hg' hg))
    (rep_congr (comp_rep (sum_rep hf' hg') (sum_rep hf hg)) fun x => by cases x <;> rfl) ?_
  change (f'.comp f).weight + (g'.comp g).weight = f'.weight + g'.weight + (f.weight + g.weight) -
    (surfaceSum S'' T'').form.maslovIndexB
      ((morphismSum f' g').push ((morphismSum f g).push (sumLagrangian S.lagrangian T.lagrangian)))
      ((morphismSum f' g').push (sumLagrangian S'.lagrangian T'.lagrangian))
      (sumLagrangian S''.lagrangian T''.lagrangian)
  rw [sum_push, sum_push, sum_push, maslovIndexB_sumLagrangian, comp_weight, comp_weight]
  ring

/-- The disjoint union of two identities is the identity. -/
theorem id_sum_id (S T : ParametrizedSurface) :
    morphismSum (Morphism.id S) (Morphism.id T) = Morphism.id (surfaceSum S T) :=
  eq_of_rep (_root_.Equiv.ext fun i => by cases i <;> rfl) (sum_rep (id_rep S) (id_rep T))
    (rep_congr (id_rep _) fun x => by cases x <;> rfl) (add_zero 0)

/-! ### Strict morphisms -/

/-- A morphism is *strict* when its integer is `0` and it carries the Lagrangian subspace onto the
Lagrangian subspace.  The integers of composites of strict morphisms need no correction. -/
def IsStrict (f : Morphism S T) : Prop :=
  f.weight = 0 ∧ f.push S.lagrangian = T.lagrangian

/-- A composite of strict morphisms is strict. -/
theorem IsStrict.comp {g : Morphism T U} {f : Morphism S T} (hg : IsStrict g) (hf : IsStrict f) :
    IsStrict (g.comp f) := by
  refine ⟨?_, by rw [comp_push, hf.2, hg.2]⟩
  rw [comp_weight_of_push_eq _ _ hg.2, hg.1, hf.1, add_zero]

/-- A disjoint union of strict morphisms is strict. -/
theorem IsStrict.sum {f : Morphism S S'} {g : Morphism T T'} (hf : IsStrict f) (hg : IsStrict g) :
    IsStrict (morphismSum f g) := by
  refine ⟨?_, (sum_push f g _ _).trans (by rw [hf.2, hg.2]; rfl)⟩
  change f.weight + g.weight = 0
  rw [hf.1, hg.1, add_zero]

/-- The identity is strict. -/
theorem isStrict_id (S : ParametrizedSurface) : IsStrict (Morphism.id S) :=
  ⟨rfl, id_push _⟩

/-- An orientation-preserving diffeomorphism of the capped surfaces which respects the parametrised
discs is a morphism, with the integer `0`. -/
def ofDiffeo (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : S.surface.orientation.Preserves T.surface.orientation φ) (σ : S.index ≃ T.index)
    (hσ : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, φ (S.disc i z) = T.disc (σ i) z) : Morphism S T where
  perm := σ
  isotopyClass := Quot.mk _ ⟨φ.toHomeomorph,
    Manifold.Orientation.homeomorphPreserves_of_mdifferentiableAt
      (fun x _ => φ.contMDiff.mdifferentiable (by simp) x) (fun x _ => hφ x), hσ⟩
  weight := 0

/-- The morphism of a diffeomorphism is represented by it. -/
theorem ofDiffeo_rep (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : S.surface.orientation.Preserves T.surface.orientation φ) (σ : S.index ≃ T.index)
    (hσ : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, φ (S.disc i z) = T.disc (σ i) z) :
    (ofDiffeo φ hφ σ hσ).IsRepresentedBy φ.toHomeomorph :=
  ⟨_, rfl⟩

/-! ### Disjoint unions up to homeomorphism -/

/-- The identification of a disjoint union with the two surfaces side by side respects the
parametrised discs. -/
theorem isDiscHomeo_homeo (P : Union S T U) :
    IsDiscHomeo (T := surfaceSum S T) P.indexEquiv P.homeo := by
  refine ⟨P.preserves, fun i z hz => ?_⟩
  obtain ⟨j, rfl⟩ := P.indexEquiv.symm.surjective i
  refine Eq.trans ?_ (congrArg (fun i => (surfaceSum S T).disc i z)
    (P.indexEquiv.apply_symm_apply j)).symm
  rcases j with j | j
  · exact P.disc_inl j z hz
  · exact P.disc_inr j z hz

/-- The identification of a disjoint union `U` of `S` and `T` with `surfaceSum S T`, a morphism with
the integer `0`. -/
def identify (P : Union S T U) : Morphism U (surfaceSum S T) where
  perm := P.indexEquiv
  isotopyClass := Quot.mk _ ⟨P.homeo, isDiscHomeo_homeo P⟩
  weight := 0

/-- The identification is represented by the homeomorphism of the disjoint union. -/
theorem identify_rep (P : Union S T U) :
    (identify P).IsRepresentedBy (T := surfaceSum S T) P.homeo :=
  ⟨isDiscHomeo_homeo P, rfl⟩

/-- The identification carries the Lagrangian subspace onto the Lagrangian subspace. -/
theorem isStrict_identify (P : Union S T U) : IsStrict (identify P) := by
  refine ⟨rfl, (push_eq_comap (identify_rep P) _).trans ?_⟩
  rw [P.lagrangian_eq]
  exact Submodule.comap_map_eq_of_injective (map_bijective (T := surfaceSum S T) P.homeo).1 _

/-- The disjoint union of two morphisms read through two given disjoint unions is their disjoint
union. -/
theorem identify_comp_morphism (P : Union S T U) (P' : Union S' T' U') (f : Morphism S S')
    (g : Morphism T T') :
    (identify P').comp (P.morphism P' f g) = (morphismSum f g).comp (identify P) := by
  obtain ⟨h, hf⟩ := exists_rep f
  obtain ⟨k, hg⟩ := exists_rep g
  refine eq_of_rep (_root_.Equiv.ext fun i => P'.indexEquiv.apply_symm_apply _)
    (comp_rep (identify_rep P') (morphism_rep P P' hf hg))
    (rep_congr (comp_rep (sum_rep hf hg) (identify_rep P)) fun x =>
      (P'.homeo.apply_symm_apply _).symm) ?_
  rw [comp_weight_of_push_eq _ _ (isStrict_identify P').2,
    comp_weight_of_push_eq_right _ _ (isStrict_identify P).2]
  exact add_comm _ _

/-- A surface is a disjoint union of `S` and `T` exactly when a homeomorphism onto `surfaceSum S T`
preserves orientation, respects the parametrised discs and carries the Lagrangian subspace onto the
Lagrangian subspace. -/
theorem nonempty_union_iff :
    Nonempty (Union S T U) ↔ ∃ (σ : U.index ≃ (surfaceSum S T).index)
      (h : U.surface.carrier ≃ₜ (surfaceSum S T).surface.carrier), IsDiscHomeo σ h ∧
        U.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
          (h : C(U.surface.carrier, (surfaceSum S T).surface.carrier))) =
            (surfaceSum S T).lagrangian := by
  refine ⟨fun ⟨P⟩ => ⟨P.indexEquiv, P.homeo, isDiscHomeo_homeo P,
    (push_eq_comap (identify_rep P) _).symm.trans (isStrict_identify P).2⟩, ?_⟩
  rintro ⟨σ, h, hh, hL⟩
  have e : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, h (U.disc (σ.symm j) z) = (surfaceSum S T).disc j z :=
    fun j z hz => (hh.2 _ z hz).trans (congrArg (fun i => (surfaceSum S T).disc i z)
      (σ.apply_symm_apply j))
  refine ⟨⟨h, hh.1, σ, fun i => e (.inl i), fun i => e (.inr i), ?_⟩⟩
  exact (Submodule.map_comap_eq_of_surjective (map_bijective h).2 U.lagrangian).symm.trans
    (congrArg _ hL)

/-! ### The canonical morphisms -/

/-- The exchange of two surfaces side by side. -/
def exchange (S T : ParametrizedSurface) : Morphism (surfaceSum S T) (surfaceSum T S) :=
  ofDiffeo (S := surfaceSum S T) (T := surfaceSum T S)
    (ClosedOrientedManifold.sumComm S.surface T.surface)
    (ClosedOrientedManifold.preserves_sumComm S.surface T.surface) (_root_.Equiv.sumComm _ _)
    (by rintro (i | i) z hz <;> rfl)

/-- The exchange carries the Lagrangian subspace onto the Lagrangian subspace. -/
theorem isStrict_exchange (S T : ParametrizedSurface) : IsStrict (exchange S T) :=
  ⟨rfl, (push_eq_comap (ofDiffeo_rep ..) _).trans (sumLagrangian_comap_sumComm _ _)⟩

/-- The exchange is natural. -/
theorem exchange_comp_sum (f : Morphism S S') (g : Morphism T T') :
    (exchange S' T').comp (morphismSum f g) = (morphismSum g f).comp (exchange S T) := by
  obtain ⟨h, hf⟩ := exists_rep f
  obtain ⟨k, hg⟩ := exists_rep g
  refine eq_of_rep (_root_.Equiv.ext fun i => by cases i <;> rfl)
    (comp_rep (ofDiffeo_rep ..) (sum_rep hf hg))
    (rep_congr (comp_rep (sum_rep hg hf) (ofDiffeo_rep ..)) fun x => by cases x <;> rfl) ?_
  rw [comp_weight_of_push_eq _ _ (isStrict_exchange S' T').2,
    comp_weight_of_push_eq_right _ _ (isStrict_exchange S T).2]
  change 0 + (f.weight + g.weight) = g.weight + f.weight + 0
  ring

/-- Exchanging two surfaces side by side twice is the identity. -/
theorem exchange_comp_exchange (S T : ParametrizedSurface) :
    (exchange T S).comp (exchange S T) = Morphism.id (surfaceSum S T) :=
  eq_of_rep (_root_.Equiv.ext fun i => by cases i <;> rfl) (comp_rep (ofDiffeo_rep ..)
    (ofDiffeo_rep ..)) (rep_congr (id_rep _) fun x => by cases x <;> rfl)
    ((isStrict_exchange T S).comp (isStrict_exchange S T)).1

/-- The change of brackets of three surfaces side by side. -/
def reassociate (S T U : ParametrizedSurface) :
    Morphism (surfaceSum (surfaceSum S T) U) (surfaceSum S (surfaceSum T U)) :=
  ofDiffeo (S := surfaceSum (surfaceSum S T) U) (T := surfaceSum S (surfaceSum T U))
    (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface)
    (ClosedOrientedManifold.preserves_sumAssoc S.surface T.surface U.surface)
    (_root_.Equiv.sumAssoc _ _ _) (by rintro ((i | i) | i) z hz <;> rfl)

/-- The change of brackets carries the Lagrangian subspace onto the Lagrangian subspace. -/
theorem isStrict_reassociate (S T U : ParametrizedSurface) : IsStrict (reassociate S T U) :=
  ⟨rfl, (push_eq_comap (ofDiffeo_rep ..) _).trans (sumLagrangian_comap_sumAssoc _ _ _)⟩

/-- The change of brackets is natural. -/
theorem reassociate_comp_sum (f : Morphism S S') (g : Morphism T T') (k : Morphism U U') :
    (reassociate S' T' U').comp (morphismSum (morphismSum f g) k) =
      (morphismSum f (morphismSum g k)).comp (reassociate S T U) := by
  obtain ⟨f', hf⟩ := exists_rep f
  obtain ⟨g', hg⟩ := exists_rep g
  obtain ⟨k', hk⟩ := exists_rep k
  refine eq_of_rep (_root_.Equiv.ext fun i => by rcases i with (i | i) | i <;> rfl)
    (comp_rep (ofDiffeo_rep ..) (sum_rep (sum_rep hf hg) hk))
    (rep_congr (comp_rep (sum_rep hf (sum_rep hg hk)) (ofDiffeo_rep ..))
      fun x => by rcases x with (x | x) | x <;> rfl) ?_
  rw [comp_weight_of_push_eq _ _ (isStrict_reassociate S' T' U').2,
    comp_weight_of_push_eq_right _ _ (isStrict_reassociate S T U).2]
  change 0 + (f.weight + g.weight + k.weight) = f.weight + (g.weight + k.weight) + 0
  ring

/-- A surface without points beside `S` is dropped. -/
def dropLeft (E S : ParametrizedSurface) [IsEmpty E.surface.carrier] :
    Morphism (surfaceSum E S) S :=
  have : IsEmpty E.index := ⟨fun i => isEmptyElim (E.disc i 0)⟩
  ofDiffeo (S := surfaceSum E S) (T := S)
    (Diffeomorph.emptySum (𝓡 2) S.surface.carrier E.surface.carrier ∞)
    (Manifold.Orientation.preserves_emptySum _ _) (_root_.Equiv.emptySum _ _)
    (by rintro (i | i) z hz <;> [exact isEmptyElim i; rfl])

/-- Dropping a surface without points is represented by the canonical diffeomorphism. -/
theorem dropLeft_rep (E S : ParametrizedSurface) [IsEmpty E.surface.carrier] :
    (dropLeft E S).IsRepresentedBy
      (Diffeomorph.emptySum (𝓡 2) S.surface.carrier E.surface.carrier ∞).toHomeomorph :=
  ⟨_, rfl⟩

/-- Dropping a surface without points carries the Lagrangian subspace onto the Lagrangian
subspace. -/
theorem isStrict_dropLeft (E S : ParametrizedSurface) [IsEmpty E.surface.carrier] :
    IsStrict (dropLeft E S) := by
  refine ⟨rfl, (push_eq_comap (dropLeft_rep E S) _).trans (Submodule.ext fun a => ?_)⟩
  have := subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ) (X := E.surface.carrier) 1
  let φ := Diffeomorph.emptySum (𝓡 2) S.surface.carrier E.surface.carrier ∞
  let b := singularCohomologyB.map ℝ ℝ 1
    (⟨φ, φ.continuous⟩ : C((E.surface.sum S.surface).carrier, S.surface.carrier)) a
  have e₁ : singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInl : C(E.surface.carrier, (E.surface.sum S.surface).carrier)) b = 0 :=
    Subsingleton.elim _ _
  have e₂ : singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInr : C(S.surface.carrier, (E.surface.sum S.surface).carrier)) b = a :=
    (map_map_singularCohomology _ _ a).trans
      (LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ 1) a)
  change singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInl b ∈ E.lagrangian ∧
    singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInr b ∈ S.lagrangian ↔ _
  rw [e₁, e₂]
  exact and_iff_right E.lagrangian.zero_mem

/-- Dropping a surface without points is natural. -/
theorem dropLeft_comp_sum (E : ParametrizedSurface) [IsEmpty E.surface.carrier]
    (f : Morphism S S') :
    (dropLeft E S').comp (morphismSum (Morphism.id E) f) = f.comp (dropLeft E S) := by
  have : IsEmpty E.index := ⟨fun i => isEmptyElim (E.disc i 0)⟩
  obtain ⟨h, hf⟩ := exists_rep f
  refine eq_of_rep (_root_.Equiv.ext fun i => by rcases i with i | i; exacts [isEmptyElim i, rfl])
    (comp_rep (dropLeft_rep E S') (sum_rep (id_rep E) hf))
    (rep_congr (comp_rep hf (dropLeft_rep E S)) fun x => by
      rcases x with x | x; exacts [isEmptyElim x, rfl]) ?_
  rw [comp_weight_of_push_eq _ _ (isStrict_dropLeft E S').2,
    comp_weight_of_push_eq_right _ _ (isStrict_dropLeft E S).2]
  change 0 + (0 + f.weight) = f.weight + 0
  ring

/-! ### Coherence -/

/-- The two ways of moving the brackets of four surfaces side by side agree. -/
theorem pentagon (S T U V : ParametrizedSurface) :
    (reassociate S T (surfaceSum U V)).comp (reassociate (surfaceSum S T) U V) =
      ((morphismSum (Morphism.id S) (reassociate T U V)).comp
        (reassociate S (surfaceSum T U) V)).comp
        (morphismSum (reassociate S T U) (Morphism.id V)) := by
  refine eq_of_rep (_root_.Equiv.ext fun i => by rcases i with ((i | i) | i) | i <;> rfl)
    (comp_rep (ofDiffeo_rep ..) (ofDiffeo_rep ..))
    (rep_congr (comp_rep (comp_rep (sum_rep (id_rep _) (ofDiffeo_rep ..)) (ofDiffeo_rep ..))
      (sum_rep (ofDiffeo_rep ..) (id_rep _))) fun x => by
        rcases x with ((x | x) | x) | x <;> rfl) ?_
  rw [((isStrict_reassociate _ _ _).comp (isStrict_reassociate _ _ _)).1,
    ((((isStrict_id _).sum (isStrict_reassociate _ _ _)).comp (isStrict_reassociate _ _ _)).comp
      ((isStrict_reassociate _ _ _).sum (isStrict_id _))).1]

/-- The two ways of moving a surface past two surfaces side by side agree. -/
theorem hexagon (S T U : ParametrizedSurface) :
    ((reassociate T U S).comp (exchange S (surfaceSum T U))).comp (reassociate S T U) =
      ((morphismSum (Morphism.id T) (exchange S U)).comp (reassociate T S U)).comp
        (morphismSum (exchange S T) (Morphism.id U)) := by
  refine eq_of_rep (_root_.Equiv.ext fun i => by rcases i with (i | i) | i <;> rfl)
    (comp_rep (comp_rep (ofDiffeo_rep ..) (ofDiffeo_rep ..)) (ofDiffeo_rep ..))
    (rep_congr (comp_rep (comp_rep (sum_rep (id_rep _) (ofDiffeo_rep ..)) (ofDiffeo_rep ..))
      (sum_rep (ofDiffeo_rep ..) (id_rep _))) fun x => by rcases x with (x | x) | x <;> rfl) ?_
  rw [(((isStrict_reassociate _ _ _).comp (isStrict_exchange _ _)).comp
      (isStrict_reassociate _ _ _)).1,
    ((((isStrict_id _).sum (isStrict_exchange _ _)).comp (isStrict_reassociate _ _ _)).comp
      ((isStrict_exchange _ _).sum (isStrict_id _))).1]

/-- The two ways of dropping a surface without points between two surfaces agree. -/
theorem triangle (S E T : ParametrizedSurface) [IsEmpty E.surface.carrier] :
    (morphismSum (Morphism.id S) (dropLeft E T)).comp (reassociate S E T) =
      morphismSum ((dropLeft E S).comp (exchange S E)) (Morphism.id T) := by
  have : IsEmpty E.index := ⟨fun i => isEmptyElim (E.disc i 0)⟩
  refine eq_of_rep (_root_.Equiv.ext fun i => by
      rcases i with (i | i) | i; exacts [rfl, isEmptyElim i, rfl])
    (comp_rep (sum_rep (id_rep _) (dropLeft_rep E T)) (ofDiffeo_rep ..))
    (rep_congr (sum_rep (comp_rep (dropLeft_rep E S) (ofDiffeo_rep ..)) (id_rep _)) fun x => by
      rcases x with (x | x) | x; exacts [rfl, isEmptyElim x, rfl]) ?_
  rw [(((isStrict_id _).sum (isStrict_dropLeft _ _)).comp (isStrict_reassociate _ _ _)).1,
    (((isStrict_dropLeft _ _).comp (isStrict_exchange _ _)).sum (isStrict_id _)).1]

end FurtherNotions.ParametrizedSum
