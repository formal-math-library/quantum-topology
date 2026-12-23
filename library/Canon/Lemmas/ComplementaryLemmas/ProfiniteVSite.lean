import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Basic
import Mathlib.Topology.Category.Profinite.Basic
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The v-site of profinite sets over a topological ring

For a topological ring `K` the profinite sets `S`, with the ring `C(S, K)` of continuous functions,
are an example of `PerfdData`: `S` stands for the space `S × Spa K`.

* `ComplementaryLemmas.ProfiniteVSite.mem_vTopology_iff`: a sieve is a v-cover exactly when it contains a
  finite family that is jointly surjective.
* `ComplementaryLemmas.ProfiniteVSite.isQuasiCompact_of_forall_exists`: a presheaf all of whose sections
  are pulled back from one section over a profinite set is quasicompact.
-/

open CategoryTheory Opposite Limits Topology AlgebraicGeometry.Perfectoid

namespace ComplementaryLemmas.ProfiniteVSite

/-- The site of the profinite sets `S` with the rings `C(S, K)`. -/
def perfdData (K : Type) [TopologicalSpace K] [CommRing K] [IsTopologicalRing K] :
    PerfdData.{1, 0, 0} Profinite.{0} where
  space := Profinite.toTopCat
  ring :=
    { obj S := CommRingCat.of C(S.unop, K)
      map {S T} f := CommRingCat.ofHom (ContinuousMap.compRightAlgHom ℤ K
        (ConcreteCategory.hom f.unop : C(T.unop, S.unop))).toRingHom }
  IsAffinoid _ := True
  openImmersion := fun _ _ f ↦ IsOpenEmbedding f
  isOpenEmbedding _ hf := hf
  compactSpace {X} _ := (inferInstance : CompactSpace X)
  exists_point {X Y Z} f g x y h :=
    ⟨Profinite.of PUnit, PUnit.unit, CompHausLike.ofHom _ (ContinuousMap.const _ x),
      CompHausLike.ofHom _ (ContinuousMap.const _ y), by ext; exact h, rfl, rfl⟩

variable {K : Type} [TopologicalSpace K] [CommRing K] [IsTopologicalRing K]

/-- The point `t` of `T` as a map. -/
def point {T : Profinite.{0}} (t : T) : Profinite.of PUnit.{1} ⟶ T :=
  CompHausLike.ofHom _ (ContinuousMap.const _ t)

theorem exists_finite_of_mem_vTopology {T : Profinite.{0}} {R : Sieve T}
    (h : R ∈ (perfdData K).vTopology T) : ∃ (ι : Type) (_ : Finite ι) (X : ι → Profinite.{0})
      (g : ∀ i, X i ⟶ T), (∀ i, R (g i)) ∧ ∀ t : T, ∃ i x, g i x = t := by
  change (perfdData K).vPrecoverage.Saturate T R at h
  induction h with
  | of X R hR =>
    rcases hR with ⟨ho, hc⟩ | ⟨W, f, rfl, -, -, hf⟩
    · choose Z f hf hx using hc
      obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (X := X) (fun x ↦ Set.range (f x))
        fun x ↦ (ho (f x) (hf x)).isOpen_range.mem_nhds (hx x)
      refine ⟨t, inferInstance, fun i ↦ Z i.1, fun i ↦ f i.1,
        fun i ↦ Sieve.le_generate R _ _ (hf i.1), fun x ↦ ?_⟩
      obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ x))
      exact ⟨⟨i, hi⟩, y, hy⟩
    · exact ⟨Unit, inferInstance, fun _ ↦ W, fun _ ↦ f,
        fun _ ↦ Sieve.le_generate _ W f Presieve.singleton.mk, fun t ↦ ⟨(), hf t⟩⟩
  | top X => exact ⟨Unit, inferInstance, fun _ ↦ X, fun _ ↦ 𝟙 X, fun _ ↦ trivial,
      fun t ↦ ⟨(), t, rfl⟩⟩
  | pullback X S _ Y f ih =>
    obtain ⟨ι, hι, Z, g, hg, hs⟩ := ih
    refine ⟨ι, hι, fun i ↦ pullback (g i) f, fun i ↦ pullback.snd (g i) f, fun i ↦ ?_, fun y ↦ ?_⟩
    · change S (pullback.snd (g i) f ≫ f)
      rw [← pullback.condition]
      exact S.downward_closed (hg i) _
    · obtain ⟨i, x, hx⟩ := hs (f y)
      have h : point x ≫ g i = point y ≫ f := by ext; exact hx
      refine ⟨i, pullback.lift (point x) (point y) h PUnit.unit, ?_⟩
      rw [← ConcreteCategory.comp_apply, pullback.lift_snd]
      rfl
  | transitive X S R _ _ ihS ihR =>
    obtain ⟨ι, hι, Z, g, hg, hs⟩ := ihS
    choose κ hκ W k hk hs' using fun i ↦ ihR (hg i)
    refine ⟨Σ i, κ i, inferInstance, fun i ↦ W i.1 i.2, fun i ↦ k i.1 i.2 ≫ g i.1,
      fun i ↦ hk i.1 i.2, fun t ↦ ?_⟩
    obtain ⟨i, z, rfl⟩ := hs t
    obtain ⟨j, w, rfl⟩ := hs' i z
    exact ⟨⟨i, j⟩, w, rfl⟩

theorem mem_vTopology_of_finite {T : Profinite.{0}} {R : Sieve T} {ι : Type} [Finite ι]
    {X : ι → Profinite.{0}} (g : ∀ i, X i ⟶ T) (hg : ∀ i, R (g i))
    (hs : ∀ t : T, ∃ i x, g i x = t) : R ∈ (perfdData K).vTopology T := by
  let Z : Profinite.{0} := Profinite.of (Σ i, X i)
  let p : Z ⟶ T := CompHausLike.ofHom _
    ⟨fun z ↦ g z.1 z.2, continuous_sigma fun i ↦ (ConcreteCategory.hom (g i)).continuous⟩
  let q (i : ι) : X i ⟶ Z := CompHausLike.ofHom _ (ContinuousMap.sigmaMk (X := fun i ↦ X i) i)
  have hp : Sieve.generate (Presieve.singleton p) ∈ (perfdData K).vTopology T :=
    Precoverage.generate_mem_toGrothendieck (show _ ∨ _ from
      .inr ⟨Z, p, rfl, trivial, trivial, fun t ↦ (hs t).elim fun i ⟨x, hx⟩ ↦ ⟨⟨i, x⟩, hx⟩⟩)
  have hq : Sieve.generate (Presieve.ofArrows X q) ∈ (perfdData K).vTopology Z := by
    refine Precoverage.generate_mem_toGrothendieck (show _ ∨ _ from .inl ⟨?_, fun z ↦ ?_⟩)
    · rintro _ _ ⟨i⟩
      exact IsOpenEmbedding.sigmaMk
    · exact ⟨X z.1, q z.1, ⟨z.1⟩, z.2, rfl⟩
  refine (perfdData K).vTopology.transitive hp _ ?_
  rintro Y _ ⟨_, a, _, ⟨⟩, rfl⟩
  refine (perfdData K).vTopology.superset_covering ?_ ((perfdData K).vTopology.pullback_stable a hq)
  rintro W b ⟨_, c, _, ⟨i⟩, hc⟩
  change R (b ≫ a ≫ p)
  rw [← Category.assoc, ← hc, Category.assoc]
  exact R.downward_closed (hg i) c

/-- The v-covers of a profinite set are the sieves that contain a finite family of maps that is
jointly surjective. -/
theorem mem_vTopology_iff {T : Profinite.{0}} {R : Sieve T} : R ∈ (perfdData K).vTopology T ↔
    ∃ (ι : Type) (_ : Finite ι) (X : ι → Profinite.{0}) (g : ∀ i, X i ⟶ T),
      (∀ i, R (g i)) ∧ ∀ t : T, ∃ i x, g i x = t :=
  ⟨exists_finite_of_mem_vTopology, fun ⟨_, _, _, g, hg, hs⟩ ↦ mem_vTopology_of_finite g hg hs⟩

/-- If every section of `F` is pulled back from one section over a profinite set, then `F` is
quasicompact. -/
theorem isQuasiCompact_of_forall_exists {F : Profinite.{0}ᵒᵖ ⥤ Type} {X : Profinite.{0}}
    (x : F.obj (op X)) (hx : ∀ (T : Profinite.{0}) (s : F.obj (op T)), ∃ h : T ⟶ X,
      F.map h.op x = s) : (perfdData K).IsQuasiCompact F := by
  intro ι Y y hy
  obtain ⟨κ, _, Z, g, hg, hs⟩ := exists_finite_of_mem_vTopology (hy X x)
  choose W a b hb hab using hg
  choose i c hc using hb
  classical
  have := Fintype.ofFinite κ
  refine ⟨Finset.univ.image i, fun T s ↦ ?_⟩
  obtain ⟨h, rfl⟩ := hx T s
  refine (perfdData K).vTopology.superset_covering ?_ ((perfdData K).vTopology.pullback_stable h
    (mem_vTopology_of_finite g (R := Sieve.generate fun T' g ↦ ∃ (j : Finset.univ.image i)
      (h : T' ⟶ Y j), F.map h.op (y j) = F.map g.op x) (fun k ↦ ⟨W k, a k, b k,
        ⟨⟨i k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩, c k, hc k⟩, hab k⟩) hs))
  rintro T' u ⟨V, d, e, ⟨j, f, hf⟩, hd⟩
  refine ⟨T', 𝟙 _, u, ⟨j, d ≫ f, ?_⟩, Category.id_comp _⟩
  rw [op_comp, Functor.map_comp_apply, hf, ← Functor.map_comp_apply, ← op_comp, hd, op_comp,
    Functor.map_comp_apply]

end ComplementaryLemmas.ProfiniteVSite
