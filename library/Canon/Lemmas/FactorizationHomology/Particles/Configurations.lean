import Canon.Lemmas.InfinityCat.SingularKan
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Finite sets of singular simplices

For an irreflexive relation on a space, the finite sets of singular simplices which are pairwise
related at every point form a Kan complex: its simplices are those of the spaces of tuples of
pairwise related points, up to the order.

## Main definitions and results

* `SSet.kanComplex_of_forall_vertex`: a criterion for Kan complexes.
* `TopCat.configurations X R`: the simplicial set of these finite sets.
* `TopCat.kanComplex_configurations`: it is a Kan complex.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

/-- A simplicial set is a Kan complex if every vertex `x` has a Kan complex over it with a vertex
`e` such that the simplices with a vertex `x` have exactly one lift with the vertex `e` there. -/
theorem SSet.kanComplex_of_forall_vertex {K : SSet.{u}}
    (h : ∀ x : K _⦋0⦌, ∃ (E : SSet.{u}) (_ : KanComplex E) (q : E ⟶ K) (e : E _⦋0⦌),
      ∀ (m : ℕ) (v : Fin (m + 1)) (S : K _⦋m⦌), K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ v).op S = x →
        ∃! s : E _⦋m⦌, q.app _ s = S ∧ E.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ v).op s = e) :
    KanComplex K := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  have hv (j : Fin (n + 2)) (hj : j ≠ i) : ∃ v : Fin (n + 1), j.succAbove v = i :=
    Fin.exists_succAbove_eq hj.symm
  choose v hv using hv
  have hm (j : Fin (n + 2)) (hj : j ≠ i) :
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (v j hj)) ≫ SSet.stdSimplex.δ j =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i) := by
    rw [← hv j hj]
    rfl
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  have hF (j hj) : K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (v j hj)).op (yonedaEquiv (f j hj)) =
      K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (v j₀ hj₀)).op (yonedaEquiv (f j₀ hj₀)) := by
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality, ← hf.ι_desc, ← hf.ι_desc,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (fun p => yonedaEquiv (p ≫ hf.desc)) ?_
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, horn.ι_ι, horn.ι_ι]
    exact (hm j hj).trans (hm j₀ hj₀).symm
  obtain ⟨E, _, q, e, hE⟩ := h _
  choose s hs using fun j hj => (hE n (v j hj) _ (hF j hj)).exists
  have hg : horn.IsCompatible fun j hj => yonedaEquiv.symm (s j hj) := by
    obtain _ | n := n
    · simp
    · intro j k hj hk hjk
      have hc := hf.δ_pred_comp j k hj hk hjk
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
      simp only [Fin.pred_succ, Fin.castPred_castSucc] at hc ⊢
      have hjk' : j ≤ k := Fin.castSucc_lt_succ_iff.1 hjk
      obtain ⟨w, hw⟩ : ∃ w : Fin (n + 1), k.succAbove w = v j.castSucc hj :=
        Fin.exists_succAbove_eq fun h => hk (by
          rw [← hv _ hj, h, Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hjk')])
      have hw' : j.succAbove w = v k.succ hk := by
        refine Fin.succAbove_right_injective (p := k.succ) ?_
        rw [hv _ hk, ← hv _ hj, ← hw]
        exact congr($(SimplexCategory.δ_comp_δ hjk').toOrderHom w)
      have hcomp (A : SSet.{u}) (l : Fin (n + 2)) (a : A _⦋n + 1⦌) :
          A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ w).op (A.δ l a) =
            A.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (l.succAbove w)).op a := by
        rw [SimplicialObject.δ, ← ConcreteCategory.comp_apply, ← A.map_comp]
        rfl
      have hq (l : Fin (n + 2)) (a : E _⦋n + 1⦌) : q.app _ (E.δ l a) = K.δ l (q.app _ a) :=
        ConcreteCategory.congr_hom (q.naturality (SimplexCategory.δ l).op) a
      have hc' : K.δ k (yonedaEquiv (f _ hj)) = K.δ j (yonedaEquiv (f _ hk)) := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, hc, stdSimplex.yonedaEquiv_δ_comp]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
      refine congrArg _ ((hE n w _ ((hcomp K k _).trans (hw ▸ hF _ hj))).unique
        ⟨(hq k _).trans (congrArg _ (hs _ hj).1), (hcomp E k _).trans (hw ▸ (hs _ hj).2)⟩
        ⟨((hq j _).trans (congrArg _ (hs _ hk).1)).trans hc'.symm,
          (hcomp E j _).trans (hw' ▸ (hs _ hk).2)⟩)
  refine ⟨hg.liftOfKanComplex ≫ q, fun j hj => ?_⟩
  rw [hg.δ_liftOfKanComplex_assoc j hj, yonedaEquiv_symm_comp, (hs j hj).1, Equiv.symm_apply_apply]

namespace TopCat

variable (X : TopCat.{u}) (R : X → X → Prop)

/-- The finite sets of singular simplices which are pairwise related at every point. -/
def configurations : SSet.{u} where
  obj d := {S : Set ((toSSet.obj X).obj d) //
    S.Finite ∧ S.Pairwise fun σ τ => ∀ p, R (toSSetObjEquiv X d σ p) (toSSetObjEquiv X d τ p)}
  map θ := ↾fun S => ⟨(toSSet.obj X).map θ '' S.1, S.2.1.image _, by
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ h p
    exact S.2.2 hσ hτ (fun e => h (congrArg _ e)) _⟩
  map_id d := ConcreteCategory.hom_ext _ _ fun S => Subtype.ext (by
    simp)
  map_comp θ η := ConcreteCategory.hom_ext _ _ fun S => Subtype.ext (by
    simp [Set.image_image])

/-- The space of the tuples of pairwise related points. -/
def relatedTuples (F : Type u) : TopCat.{u} :=
  of {f : F → X // Pairwise fun x y => R (f x) (f y)}

variable {X R}

namespace relatedTuples

variable {F : Type u}

/-- A point of a tuple. -/
def coord (x : F) : relatedTuples X R F ⟶ X :=
  ofHom ⟨fun f => f.1 x, (continuous_apply x).comp continuous_subtype_val⟩

/-- Families of tuples are equal if their points are. -/
theorem ext {d : SimplexCategoryᵒᵖ} {σ τ : (toSSet.obj (relatedTuples X R F)).obj d}
    (h : ∀ x, (toSSet.map (coord x)).app d σ = (toSSet.map (coord x)).app d τ) : σ = τ :=
  (toSSetObjEquiv _ d).injective <| ContinuousMap.ext fun p => Subtype.ext <| funext fun x =>
    congr(toSSetObjEquiv X d $(h x) p)

/-- Pairwise related singular simplices are the points of a family of tuples. -/
theorem exists_simplex {d : SimplexCategoryᵒᵖ} {σ : F → (toSSet.obj X).obj d}
    (h : Pairwise fun x y => ∀ p, R (toSSetObjEquiv X d (σ x) p) (toSSetObjEquiv X d (σ y) p)) :
    ∃ τ : (toSSet.obj (relatedTuples X R F)).obj d, ∀ x, (toSSet.map (coord x)).app d τ = σ x :=
  ⟨(toSSetObjEquiv _ d).symm
    ⟨fun p => ⟨fun x => toSSetObjEquiv X d (σ x) p, fun _ _ hxy => h hxy p⟩,
      Continuous.subtype_mk (continuous_pi fun _ => map_continuous _) _⟩, fun _ => rfl⟩

/-- The configurations of the points of tuples. -/
def toConfigurations [Finite F] : toSSet.obj (relatedTuples X R F) ⟶ configurations X R where
  app d := ↾fun σ => ⟨Set.range fun x => (toSSet.map (coord x)).app d σ, Set.finite_range _, by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h p
    exact (toSSetObjEquiv _ d σ p).2 fun e => h (e ▸ rfl)⟩
  naturality d e θ := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext <|
    (congrArg Set.range (funext fun x => ConcreteCategory.congr_hom
      ((toSSet.map (coord x)).naturality θ) σ)).trans (Set.range_comp ((toSSet.obj X).map θ)
        fun x => (toSSet.map (coord x)).app d σ)

end relatedTuples

/-- Simplices of a configuration that agree somewhere are equal. -/
theorem eq_of_map_eq (hR : ∀ x, ¬ R x x) {d e : SimplexCategory} (g : d ⟶ e)
    {S : (configurations X R).obj (op e)} {σ τ : (toSSet.obj X).obj (op e)} (hσ : σ ∈ S.1)
    (hτ : τ ∈ S.1) (h : (toSSet.obj X).map g.op σ = (toSSet.obj X).map g.op τ) : σ = τ := by
  by_contra hne
  let p : stdSimplex ℝ (Fin (d.len + 1)) := stdSimplex.vertex 0
  have h1 := S.2.2 hσ hτ hne (stdSimplex.map g p)
  have h2 := congr(toSSetObjEquiv X _ $h p)
  rw [toSSetObjEquiv_naturality_apply, toSSetObjEquiv_naturality_apply] at h2
  rw [h2] at h1
  exact hR _ h1

/-- The configurations of an irreflexive relation are a Kan complex. -/
theorem kanComplex_configurations (hR : ∀ x, ¬ R x x) : SSet.KanComplex (configurations X R) := by
  refine SSet.kanComplex_of_forall_vertex fun F => ?_
  have := F.2.1.to_subtype
  obtain ⟨e, he⟩ := relatedTuples.exists_simplex (R := R) (σ := fun x : F.1 => x.1)
    fun x y h => F.2.2 x.2 y.2 fun e => h (Subtype.ext e)
  refine ⟨_, inferInstance, relatedTuples.toConfigurations (F := F.1), e, fun m v S hS => ?_⟩
  have hS' : (toSSet.obj X).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ v).op '' S.1 = F.1 :=
    congrArg Subtype.val hS
  have hσ (x : F.1) : ∃ σ ∈ S.1, (toSSet.obj X).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ v).op σ = x.1 :=
    (Set.ext_iff.1 hS' x.1).2 x.2
  choose σ hσ hσx using hσ
  have hv (x : F.1) (τ : (toSSet.obj (relatedTuples X R F.1)) _⦋m⦌) :
      (toSSet.map (relatedTuples.coord x)).app _ ((toSSet.obj _).map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ v).op τ) = (toSSet.obj X).map
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ v).op ((toSSet.map (relatedTuples.coord x)).app _ τ) :=
    ConcreteCategory.congr_hom ((toSSet.map (relatedTuples.coord x)).naturality _) τ
  obtain ⟨s, hs⟩ := relatedTuples.exists_simplex (R := R) (σ := σ) fun x y h =>
    S.2.2 (hσ x) (hσ y) fun e => h (Subtype.ext (by rw [← hσx, e, hσx]))
  refine ⟨s, ⟨Subtype.ext (Set.ext fun τ => ⟨?_, fun hτ => ?_⟩), relatedTuples.ext fun x => ?_⟩,
    fun t ht => relatedTuples.ext fun x => ?_⟩
  · rintro ⟨x, rfl⟩
    exact Set.mem_of_eq_of_mem (hs x) (hσ x)
  · exact ⟨⟨_, hS' ▸ Set.mem_image_of_mem _ hτ⟩,
      (hs _).trans (eq_of_map_eq hR _ (hσ _) hτ (hσx _))⟩
  · exact (hv x s).trans ((congrArg _ (hs x)).trans ((hσx x).trans (he x).symm))
  · refine (eq_of_map_eq hR (SimplexCategory.const ⦋0⦌ ⦋m⦌ v) (S := S) ?_ (hσ x) ?_).trans
      (hs x).symm
    · rw [← ht.1]
      exact ⟨x, rfl⟩
    · rw [← hv, ht.2, he, hσx]

end TopCat

end
