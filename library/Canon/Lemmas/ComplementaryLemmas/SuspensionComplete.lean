import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ConstantPaths
import Canon.Lemmas.ComplementaryLemmas.SegalSuspension.Segal

/-!
# Suspensions are complete Segal spaces

Every Segal category is a Segal space. It is complete when its invertible edges are identities, and
so the suspension of a space is an `(∞, 1)`-category.

## Main results

* `ComplementaryLemmas.isSegalSpace_of_isSegalCategory`: Segal categories are Segal spaces.
* `ComplementaryLemmas.isCompleteSegalSpace_suspension`: the suspension of a space is complete.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplexCategory DeltaGeneratedQuillen unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- The paths of a discrete space are constant. -/
theorem eq_of_joined_points {T : Type*} [TopologicalSpace T] [DiscreteTopology T] (a b : T)
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  exact (isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩

section SegalCategory

variable (X : SimplicialObject DeltaGenerated.{u}) (n : ℕ)

/-- The chains of edges of a simplicial space whose consecutive ends are joined by paths. -/
abbrev PathChain : Type u :=
  {e : (Fin (n + 1) → X _⦋1⦌) × (Fin n → C(I, X _⦋0⦌)) // ∀ i : Fin n,
    e.2 i 0 = (X.δ 0).hom.hom (e.1 i.castSucc) ∧ e.2 i 1 = (X.δ 1).hom.hom (e.1 i.succ)}

/-- A chain of edges, with constant paths. -/
def toPathChain : C(X.segalTarget (n + 1), PathChain X n) where
  toFun t := ⟨(fun i => (Multiequalizer.ι (X.spineIndex (n + 1)) (.inr i)).hom.hom t,
    fun i => .const I ((X.δ 0).hom.hom
      ((Multiequalizer.ι (X.spineIndex (n + 1)) (.inr i.castSucc)).hom.hom t))), fun i => ⟨rfl,
      congrArg (fun f => f.hom.hom t)
        ((Multiequalizer.condition (X.spineIndex (n + 1)) (.inr i.castSucc)).trans
          (Multiequalizer.condition (X.spineIndex (n + 1)) (.inl i.succ)).symm)⟩⟩
  continuous_toFun := ((continuous_pi fun _ => ContinuousMap.continuous _).prodMk
    (continuous_pi fun _ => ContinuousMap.continuous_const'.comp
      ((ContinuousMap.continuous _).comp (ContinuousMap.continuous _)))).subtype_mk _

variable {X n}

/-- The vertices of a chain of edges. -/
def pathChainVertex : Fin (n + 2) → C(PathChain X n, X _⦋0⦌) :=
  Fin.cases ⟨fun e => (X.δ 1).hom.hom (e.1.1 0), by fun_prop⟩
    fun i => ⟨fun e => (X.δ 0).hom.hom (e.1.1 i), by fun_prop⟩

/-- In a simplicial space with a discrete space of vertices, consecutive edges of a chain with
paths have the same end. -/
theorem source_pathChain [DiscreteTopology (X _⦋0⦌)] (e : PathChain X n) (i : Fin (n + 1)) :
    (X.δ 1).hom.hom (e.1.1 i) = pathChainVertex i.castSucc e := by
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    exact (e.2 j).2.symm.trans
      ((PreconnectedSpace.constant inferInstance (e.1.2 j).continuous).trans (e.2 j).1)

/-- The point of the target of the Segal map given by a chain of edges. -/
def ofPathChain [DiscreteTopology (X _⦋0⦌)] :
    TopCat.toDeltaGenerated.obj (.of (PathChain X n)) ⟶ X.segalTarget (n + 1) :=
  Multiequalizer.lift _ _
    (fun a => match a with
      | .inl i => ObjectProperty.homMk (TopCat.ofHom
          ((pathChainVertex i).comp (DeltaGeneratedSpace.counitMap _)))
      | .inr i => ObjectProperty.homMk (TopCat.ofHom
          ((⟨fun e => e.1.1 i, by fun_prop⟩ : C(PathChain X n, X _⦋1⦌)).comp
            (DeltaGeneratedSpace.counitMap _))))
    (by
      rintro (i | i)
      · ext e
        exact source_pathChain _ i
      · rfl)

theorem ofPathChain_vertex [DiscreteTopology (X _⦋0⦌)] (i : Fin (n + 2))
    (e : TopCat.toDeltaGenerated.obj (.of (PathChain X n))) :
    (Multiequalizer.ι (X.spineIndex (n + 1)) (.inl i)).hom.hom (ofPathChain.hom.hom e) =
      pathChainVertex (X := X) (n := n) i e :=
  congrArg (fun f => f.hom.hom e) (Multiequalizer.lift_ι (X.spineIndex (n + 1)) _ _ _ (.inl i))

theorem ofPathChain_edge [DiscreteTopology (X _⦋0⦌)] (i : Fin (n + 1))
    (e : TopCat.toDeltaGenerated.obj (.of (PathChain X n))) :
    (Multiequalizer.ι (X.spineIndex (n + 1)) (.inr i)).hom.hom (ofPathChain.hom.hom e) =
      (show PathChain X n from e).1.1 i :=
  congrArg (fun f => f.hom.hom e) (Multiequalizer.lift_ι (X.spineIndex (n + 1)) _ _ _ (.inr i))

theorem toPathChain_ofPathChain [DiscreteTopology (X _⦋0⦌)]
    (e : TopCat.toDeltaGenerated.obj (.of (PathChain X n))) :
    toPathChain X n (ofPathChain.hom.hom e) = (show PathChain X n from e) :=
  Subtype.ext (Prod.ext (funext fun i => ofPathChain_edge i e) (funext fun i =>
    ContinuousMap.ext fun _ => (congrArg (X.δ 0).hom.hom (ofPathChain_edge i.castSucc e)).trans
      (((show PathChain X n from e).2 i).1.symm.trans
        (PreconnectedSpace.constant inferInstance (ContinuousMap.continuous _)))))

theorem ofPathChain_toPathChain [DiscreteTopology (X _⦋0⦌)] :
    ObjectProperty.homMk (TopCat.ofHom (DeltaGeneratedSpace.liftMap (toPathChain X n))) ≫
      ofPathChain = 𝟙 (X.segalTarget (n + 1)) := by
  refine Multiequalizer.hom_ext _ _ _ ?_
  rintro (i | i)
  · ext t
    refine (ofPathChain_vertex i _).trans ?_
    induction i using Fin.cases with
    | zero =>
      exact congrArg (fun f : X.segalTarget (n + 1) ⟶ X _⦋0⦌ => f.hom.hom t)
        (Multiequalizer.condition (X.spineIndex (n + 1)) (.inl 0))
    | succ j =>
      exact congrArg (fun f : X.segalTarget (n + 1) ⟶ X _⦋0⦌ => f.hom.hom t)
        (Multiequalizer.condition (X.spineIndex (n + 1)) (.inr j))
  · ext t
    exact ofPathChain_edge i _

/-- Segal categories are Segal spaces. -/
theorem isSegalSpace_of_isSegalCategory (h : X.IsSegalCategory) :
    SimplicialObject.IsSegalSpace (X ⋙ DeltaGenerated.deltaGeneratedToTop) := fun n => by
  have := h.1
  refine (weakHomotopyEquivalences_toDeltaGenerated_map_iff _).2 ?_
  have h1 : IsPiBijective (DeltaGeneratedSpace.liftMap (toPathChain X n)) :=
    isPiBijective_of_inverse _ ofPathChain.hom.hom
      (congrArg (fun f : X.segalTarget (n + 1) ⟶ X.segalTarget (n + 1) => f.hom.hom)
        ofPathChain_toPathChain)
      (ContinuousMap.ext toPathChain_ofPathChain)
  have h2 := isPiBijective_comp (f := (X.segalMap (n + 1)).hom.hom) (h.2 (n + 1))
    (isPiBijective_comp h1 DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap)
  have he (x : X _⦋n + 1⦌) (i : Fin (n + 1)) : (Multiequalizer.ι (X.spineIndex (n + 1))
      (.inr i)).hom.hom ((X.segalMap (n + 1)).hom.hom x) = (X.map (mkOfSucc i).op).hom.hom x :=
    congrArg (fun f => f.hom.hom x) (segalMap_ι_edge i)
  refine (congrArg (fun f : C(X _⦋n + 1⦌, PathChain X n) => IsPiBijective f)
    (ContinuousMap.ext fun x => ?_)).mp h2
  exact Subtype.ext (Prod.ext (funext (he x)) (funext fun i => ContinuousMap.ext fun t =>
    congrArg (X.δ 0).hom.hom (he x i.castSucc)))

end SegalCategory

/-- A simplicial space with a discrete space of vertices is complete if its invertible edges are
degenerate. -/
theorem isComplete_of_isInvertible {X : SimplicialObject TopCat.{u}}
    (h₀ : DiscreteTopology (X _⦋0⦌))
    (h : ∀ f : X _⦋1⦌, X.IsInvertible f → ∃ x : X _⦋0⦌, X.σ 0 x = f) : X.IsComplete := by
  refine ⟨X.isInvertible_σ, DeltaGenerated.weakHomotopyEquivalences_of_bijective _
    (TopCat.eq_of_joined_toDeltaGenerated ?_) ⟨fun x y hxy =>
      Function.LeftInverse.injective X.δ_zero_σ_zero (congrArg Subtype.val hxy), ?_⟩⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    obtain ⟨x, rfl⟩ := h a ha
    obtain ⟨y, rfl⟩ := h b hb
    exact Subtype.ext (congrArg (X.σ 0) ((X.δ_zero_σ_zero x).symm.trans ((eq_of_joined_points _ _
      (hab.map ((X.δ 0).hom.continuous.comp continuous_subtype_val))).trans
        (X.δ_zero_σ_zero y))))
  · rintro ⟨f, hf⟩
    obtain ⟨x, rfl⟩ := h f hf
    exact ⟨x, rfl⟩

variable {W : Type u} [TopologicalSpace W]

/-- The suspension of a space is a complete Segal space. -/
theorem isCompleteSegalSpace_suspension :
    SimplicialObject.IsCompleteSegalSpace (suspension W ⋙ DeltaGenerated.deltaGeneratedToTop) := by
  refine ⟨isSegalSpace_of_isSegalCategory isSegalCategory_suspension,
    isComplete_of_isInvertible discreteTopology_suspension fun f hf => ?_⟩
  have : DiscreteTopology (suspension W _⦋0⦌) := discreteTopology_suspension
  obtain ⟨g, h1, h0⟩ := SimplicialObject.exists_reverse_of_isInvertible
    (eq_of_joined_points (T := suspension W _⦋0⦌)) hf
  have h1' : (show SuspensionLevel W 1 from g).1.down 0 =
      (show SuspensionLevel W 1 from f).1.down 1 :=
    congrArg (fun x : SuspensionLevel W 0 => x.1.down 0) h1
  have h0' : (show SuspensionLevel W 1 from g).1.down 1 =
      (show SuspensionLevel W 1 from f).1.down 0 :=
    congrArg (fun x : SuspensionLevel W 0 => x.1.down 0) h0
  have h : (show SuspensionLevel W 1 from f).1.down 0 =
      (show SuspensionLevel W 1 from f).1.down 1 :=
    le_antisymm (OrderHom.monotone _ (Fin.zero_le _))
      (h1' ▸ h0' ▸ (show SuspensionLevel W 1 from g).1.down.monotone (Fin.zero_le _))
  exact ⟨(suspension W).δ 1 f, suspensionEdge_ext rfl h fun k => (lt_irrefl _ k.down).elim⟩

/-- A complete Segal space is a complete 1-fold Segal space. -/
theorem isCompleteSegalSpace_one {X : SimplicialObject DeltaGenerated.{u}}
    (hX : SimplicialObject.IsCompleteSegalSpace (X ⋙ DeltaGenerated.deltaGeneratedToTop)) :
    NFoldSimplicialObject.IsCompleteSegalSpace (n := 1)
      (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ X) := by
  have h (p : Fin 1) (F : Fin 1 → SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ) :
      Functor.pi' (fun j => if j = p then 𝟭 _ else F j) = Functor.pi' fun _ => 𝟭 _ :=
    congrArg Functor.pi' (funext fun j => if_pos (Subsingleton.elim j p))
  refine ⟨⟨fun p k => ?_, fun p k l => ?_⟩, fun p k => ?_⟩
  · rw [h]
    exact hX.1
  · have h0 : (fun j : Fin 1 => if j < p then (Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj (k j)
        else if j = p then (Functor.const _).obj (op ⦋0⦌) else Pi.eval _ j) =
          fun _ => (Functor.const _).obj (op ⦋0⦌) :=
      funext fun j => (if_neg (by omega)).trans (if_pos (Subsingleton.elim j p))
    rw [h0]
    change DeltaGenerated.weakHomotopyEquivalences (X.map (𝟙 _))
    rw [X.map_id]
    exact NFoldSimplicialObject.ConstPlumbing.weakHomotopyEquivalences_id _
  · rw [h]
    exact hX.2

/-- The suspension of a space is an `(∞, 1)`-category. -/
theorem isCompleteSegalSpace_one_suspension : NFoldSimplicialObject.IsCompleteSegalSpace (n := 1)
    (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ suspension W) :=
  isCompleteSegalSpace_one isCompleteSegalSpace_suspension

end ComplementaryLemmas
