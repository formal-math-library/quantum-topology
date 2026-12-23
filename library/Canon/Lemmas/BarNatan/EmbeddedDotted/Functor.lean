/-
The functor that forgets how a dotted cobordism is embedded, over any ring.
-/
import Canon.Lemmas.BarNatan.DottedRelations
import Canon.Lemmas.BarNatan.EmbeddedDotted.Category
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordsCurtain
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordsIsotopy
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordsRelations
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfaceStack
import Canon.Lemmas.RibbonGraph.Surface.FreeLift

/-!
# Forgetting the embedding of a dotted cobordism

The category `EmbeddedCob3Dotl R P` of embedded dotted cobordisms is compared with the category
`Cob3Dotl R k` of abstract ones.  A functor forgets the embedding when it takes every curve to a
smoothing with the same arcs and circles, and every surface with dots to the abstract surface with
the same boundary, components, genera and numbers of dots.  There is such a functor.

## Main definitions

* `BarNatan.EmbeddedCob3Dotl.ForgetsEmbedding`: a functor forgets the embedding.

## Main results

* `BarNatan.EmbeddedCob3Dotl.exists_forgetsEmbedding`: there is a linear functor that does.
-/

open CategoryTheory Set Metric Topology ComparisonTheorems.WehrliEmbedded FurtherNotions
  FurtherNotions.AnnularCobordism

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open BarNatan

variable {k : ℕ} {X Y : Smoothing k} {p : Fin k → ℂ} {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ}
  {T T' : Set ℂ} {A : DecoratedCobordism (range p) T T'} {C : DottedCobordism X Y}
  {e : ℂ × ℝ → ℂ × ℝ} {a b : ℂ × ℝ}

/-- If a surface has two dots on one sheet, then a component of its record has two dots. -/
theorem Records.exists_two_dots (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hA : Records p γ γ' A.surface A.dots C) (he : IsBall e) (hab : a ≠ b)
    (h : A.LooksLike e {q | q.2 = 0} {a, b}) :
    (∃ x, 1 < C.dots x) ∨ ∃ c ∈ C.closed, 1 < c.2 := by
  classical
  obtain ⟨P, hP⟩ := exists_areComponents hX hY A.isCobordism A.finite_dots
  have := A.finite_pieces
  have := Fintype.ofFinite (pieces A.surface)
  rw [(hP.records_iff hX hY A.isCobordism).1 hA]
  have hd : ∀ {q}, q ∈ ({a, b} : Set (ℂ × ℝ)) → e q ∈ A.dots := fun hq => h.2.ge hq
  have hmem : ∀ {q}, q ∈ ({a, b} : Set (ℂ × ℝ)) → e q ∈ A.surface := fun hq =>
    A.dots_subset_surface (hd hq)
  let K : pieces A.surface := ⟨_, mem_image_of_mem _ (hmem (mem_insert a {b}))⟩
  have hK : ∀ {q}, q ∈ ({a, b} : Set (ℂ × ℝ)) → e q ∈ (K : Set (ℂ × ℝ)) := fun {q} hq => by
    have h1 : IsPreconnected (e '' {q | q.2 = 0}) :=
      ((convex_hyperplane (LinearMap.snd ℝ ℂ ℝ).isLinear 0).isPreconnected).image e
        he.1.continuous.continuousOn
    refine h1.subset_connectedComponentIn (mem_image_of_mem e (h.1.le (hmem (mem_insert a {b})))) ?_
      (mem_image_of_mem e (h.1.le (hmem hq)))
    rintro _ ⟨x, hx, rfl⟩
    exact h.1.ge hx
  have h2 : 1 < P.dots K := by
    have h3 : ({e a, e b} : Set (ℂ × ℝ)) ⊆ A.dots ∩ K := by
      rintro _ (rfl | rfl)
      exacts [⟨hd (mem_insert _ _), hK (mem_insert _ _)⟩,
        ⟨hd (mem_insert_of_mem _ rfl), hK (mem_insert_of_mem _ rfl)⟩]
    have h4 := encard_le_encard h3
    rw [encard_pair (he.2.1.ne hab), (hP.hasGenusAndDots K).2] at h4
    exact_mod_cast h4
  by_cases hKP : K ∈ range P.piece
  · obtain ⟨x, hx⟩ := hKP
    exact Or.inl ⟨x, h2.trans_eq (congrArg P.dots hx.symm)⟩
  · refine Or.inr ⟨(P.genus K, P.dots K), ?_, h2⟩
    rw [Pieces.closed_record, Multiset.mem_sum]
    exact ⟨K, Finset.mem_filter.2 ⟨Finset.mem_univ K, hKP⟩, Multiset.mem_singleton_self _⟩

end ComparisonTheorems.WehrliEmbedded

namespace BarNatan

variable {R : Type} [CommRing R] {k : ℕ}

/-- The classes of abstract dotted cobordisms respect the sphere, the dot and the neck-cutting
relation. -/
theorem Cob3Dotl.isLocal_homMk (X Y : Smoothing k) :
    IsLocal (Cob3Dotl.homMk R : DottedCobordism X Y → _) where
  sphere := Cob3Dotl.homMk_eq_zero_of_sphere R
  dot := Cob3Dotl.homMk_addClosed_zero_one R
  neck := Cob3Dotl.homMk_neckOff R

namespace EmbeddedCob3Dotl

/-- The functor `F` **forgets the embedding** of dotted cobordisms: it takes every curve to a
smoothing with the same arcs and the same circles, and every surface with dots in the cylinder over
the disc to the abstract surface which has the same boundary, the same components, with their
genera, and the same number of dots on each of them.  The boundary points `p i` are distinct points
of the unit circle, numbered along it.  The names `γ` say which circle of a curve a loop of its
smoothing stands for. -/
def ForgetsEmbedding (p : Fin k → ℂ) (F : EmbeddedCob3Dotl R (range p) ⥤ Cob3Dotl R k) : Prop :=
  ∃ γ : ∀ O, (Cob3Dotl.smoothing R (F.obj O)).Loop → Set ℂ,
    (∀ O, RecordsCurve p O.curve.1 (Cob3Dotl.smoothing R (F.obj O)) (γ O)) ∧
    ∀ (O O' : EmbeddedCob3Dotl R (range p))
      (S : DecoratedCobordism (range p) O.curve.1 O'.curve.1),
      ∃ C, Records p (γ O) (γ O') S.surface S.dots C ∧ F.map (homMk S) = Cob3Dotl.homMk R C

variable {p : Fin k → ℂ} {X : Curve (range p) → Smoothing k} {γ : ∀ O, (X O).Loop → Set ℂ}

/-- The records of curves and surfaces, for given records of the curves. -/
def recordFunctor (R : Type) [CommRing R] (hp : Function.Injective p)
    (hX : ∀ O : Curve (range p), RecordsCurve p O.1 (X O) (γ O)) :
    Curve (range p) ⥤ Cob3Dotl R k :=
  have key {O O' : Curve (range p)} (A : DecoratedCobordism (range p) O.1 O'.1) :=
    (exists_records (hX O) (hX O') A).choose_spec
  { obj := fun O => Cob3Dotl.of R (X O)
    map := fun {O O'} => Quotient.lift
      (fun A => Cob3Dotl.homMk R (exists_records (hX O) (hX O') A).choose) fun A B h =>
        congrArg (Cob3Dotl.homMk R)
          (((key A).of_isotopic (hX O) (hX O') h).unique (hX O) (hX O') (key B))
    map_id := fun O => (congrArg (Cob3Dotl.homMk R) ((key _).unique (hX O) (hX O)
      (records_curtain hp O.2 (hX O)))).trans (Cob3Dotl.homMk_id R (X O))
    map_comp := by
      rintro O₁ O₂ O₃ ⟨A⟩ ⟨B⟩
      exact (congrArg (Cob3Dotl.homMk R) ((key _).unique (hX O₁) (hX O₃)
        ((key A).comp hp (hX O₁) (hX O₂) (hX O₃) (key B)))).trans (Cob3Dotl.homMk_comp R _ _).symm }

/-- The record of a surface. -/
theorem exists_recordFunctor_map (hp : Function.Injective p)
    (hX : ∀ O : Curve (range p), RecordsCurve p O.1 (X O) (γ O)) {O O' : Curve (range p)}
    (A : DecoratedCobordism (range p) O.1 O'.1) :
    ∃ C, Records p (γ O) (γ O') A.surface A.dots C ∧
      (RibbonGraphB.freeLift R (recordFunctor R hp hX)).map (embeddedMk R A) =
        Cob3Dotl.homMk R C :=
  ⟨_, (exists_records (hX O) (hX O') A).choose_spec,
    RibbonGraphB.freeLift_map_embedding R (recordFunctor R hp hX) _⟩

/-- The records respect the local relations. -/
theorem freeLift_recordFunctor_map_eq_zero (hp : Function.Injective p)
    (hX : ∀ O : Curve (range p), RecordsCurve p O.1 (X O) (γ O)) {O O' : Curve (range p)}
    {x : Free.of R O ⟶ Free.of R O'} (hx : x ∈ embeddedGen R O O') :
    (RibbonGraphB.freeLift R (recordFunctor R hp hX)).map x = 0 := by
  have key := exists_recordFunctor_map (R := R) hp hX (O := O) (O' := O')
  have hl := Cob3Dotl.isLocal_homMk (R := R) (X O) (X O')
  obtain ⟨e, he, ⟨A, h, rfl⟩ | ⟨A, B, a, h, h', ho, rfl⟩ | ⟨A, a, b, hab, h, rfl⟩ |
    ⟨A, B, B', a, b, ha, hb, h, h₁, h₂, ho₁, ho₂, rfl⟩⟩ := hx
  · obtain ⟨C, hC, hF⟩ := key A
    exact hF.trans (hC.apply_eq_zero (hX O) (hX O') hl he h)
  · obtain ⟨C, hC, hF⟩ := key A
    obtain ⟨D, hD, hG⟩ := key B
    exact (Functor.map_sub _).trans (sub_eq_zero.2
      (hF.trans ((hC.apply_eq (hX O) (hX O') hD hl he h h' ho).trans hG.symm)))
  · obtain ⟨C, hC, hF⟩ := key A
    refine hF.trans ?_
    rcases hC.exists_two_dots (hX O) (hX O') he hab h with ⟨x, hx⟩ | ⟨c, hc, hx⟩
    · exact Cob3Dotl.homMk_eq_zero_of_two_le_dots R C x hx
    · exact Cob3Dotl.homMk_eq_zero_of_two_le_closed R C c hc hx
  · obtain ⟨C, hC, hF⟩ := key A
    obtain ⟨D, hD, hG⟩ := key B
    obtain ⟨D', hD', hG'⟩ := key B'
    exact (Functor.map_sub _).trans (sub_eq_zero.2 (hF.trans
      ((hC.apply_eq_add hp (hX O) (hX O') hD hD' hl he ha hb h h₁ h₂ ho₁ ho₂).trans
        ((Functor.map_add _).trans (congrArg₂ (· + ·) hG hG')).symm)))

/-- **Forgetting the embedding** is a linear functor. -/
theorem exists_forgetsEmbedding (R : Type) [CommRing R] (hp : Function.Injective p)
    (h : ∀ i j l, i < j → j < l → 0 < side (p i) (p j) (p l)) :
    ∃ F : EmbeddedCob3Dotl R (range p) ⥤ Cob3Dotl R k,
      ForgetsEmbedding p F ∧ F.Additive ∧ F.Linear R := by
  have key : ∀ O : Curve (range p), ∃ (X : Smoothing k) (γ : X.Loop → Set ℂ),
      RecordsCurve p O.1 X γ := fun O => by
    obtain ⟨X, γ, h1, h2, -⟩ := exists_smoothing hp h O.2
    exact ⟨X, γ, O.2, fun i => (h1 i).1.right_mem, h2⟩
  choose X γ hX using key
  let G := RibbonGraphB.freeLift R (recordFunctor R hp hX)
  let F : EmbeddedCob3Dotl R (range p) ⥤ Cob3Dotl R k := CategoryTheory.Quotient.lift _ G
    fun _ _ _ _ h => RibbonGraphB.map_eq_of_relatorRel R (Free.of R) (embeddedRelators R _) G
      (fun _ hx => freeLift_recordFunctor_map_eq_zero hp hX hx) h
  have hF : ∀ {O O' : EmbeddedCob3Dotl R (range p)} (f : O ⟶ O'), ∃ g : O.as ⟶ O'.as,
      (CategoryTheory.Quotient.functor (embeddedRel R _)).map g = f := fun f =>
    (CategoryTheory.Quotient.functor (embeddedRel R _)).map_surjective f
  refine ⟨F, ⟨fun O => γ O.curve, fun O => hX O.curve, fun O O' S =>
    exists_recordFunctor_map hp hX S⟩, ⟨fun {O O' f g} => ?_⟩, ⟨fun {O O'} f r => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := hF f
    obtain ⟨g, rfl⟩ := hF g
    exact G.map_add
  · obtain ⟨f, rfl⟩ := hF f
    exact G.map_smul r f

end EmbeddedCob3Dotl

end BarNatan
