/-
Codescent of factorization algebras over the Čech nerves of covers.
-/
import Canon.Lemmas.Checks.FactorizationHomology.Proofs.InterClosedCovers

/-!
# Codescent over the Čech nerve of a cover

The codescent of a factorization algebra is asked over the sieve that a cover generates.  The
intersections of finitely many members of the cover, indexed by the simplices of its Čech nerve,
are cofinal in this sieve: the simplices whose intersection contains a given open are the tuples of
members that contain it, and these form a contractible category.  So the sieve has the same colimit
as the Čech nerve.

## Main definitions and results

* `FactorizationHomology.Checks.CechSimplex ι`: the simplices `(i_0, …, i_n)` of the Čech nerve of
  a cover with index set `ι`, a category.
* `FactorizationHomology.Checks.CechSimplex.isCofinal_toSieve`: the Čech nerve is cofinal in the
  sieve.
* `FactorizationHomology.Checks.isFactorizationAlgebra_iff_cech`: factorization algebras by the Čech
  nerves of Weiss covers.

See more: Costello and Gwilliam, *Factorization algebras in quantum field theory 1*, Section 6.1.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory TopologicalSpace
  InfinityCat

noncomputable section

namespace FactorizationHomology.Checks

/-- The nerve of a category is weakly contractible if some endofunctor has natural
transformations to the identity and to a constant functor. -/
theorem isContractible_nerve_of_span {I : Type u} [Category.{v} I] {F : I ⥤ I} (α : F ⟶ 𝟭 I)
    {o : I} (β : F ⟶ (Functor.const I).obj o) : (nerve I).IsContractible := by
  refine isContractible_of_finite_eqvGen_homotopy fun S _ s => ⟨nerveEquiv.symm o, ?_⟩
  have h {G : I ⥤ I} (γ : F ⟶ G) {t : S ⟶ nerve I} (ht : s ≫ nerveMap G = t) :
      Relation.EqvGen (fun a b : S ⟶ nerve I => Nonempty (Homotopy a b)) (s ≫ nerveMap F) t := by
    refine .rel _ _ ⟨RelativeMorphism.Homotopy.mk (s ▷ Δ[1] ≫ nerveHomotopy γ) ?_ ?_
      (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩
    · rw [ι₀_comp_assoc, ι₀_nerveHomotopy]
      rfl
    · rw [ι₁_comp_assoc, ι₁_nerveHomotopy, ht]
      rfl
  exact ((h α rfl).symm _ _).trans _ _ _
    (h β ((congrArg (s ≫ ·) (nerveMap_const o)).trans (comp_const s _)))

/-- The simplices of the Čech nerve of a cover with index set `ι`: the tuples `(i_0, …, i_n)`. -/
structure CechSimplex (ι : Type u) : Type u where
  /-- The dimension `n`. -/
  dim : ℕ
  /-- The indices `i_0, …, i_n`. -/
  index : Fin (dim + 1) → ι

namespace CechSimplex

variable {ι : Type u}

/-- A morphism from a tuple to another finds the entries of the second, in order, in the first:
these are the structure maps of the Čech nerve. -/
instance category : Category.{0} (CechSimplex ι) where
  Hom i j := {θ : Fin (j.dim + 1) →o Fin (i.dim + 1) // i.index ∘ θ = j.index}
  id i := ⟨OrderHom.id, rfl⟩
  comp f g := ⟨f.1.comp g.1, (congrArg (· ∘ g.1) f.2).trans g.2⟩

variable {X : Type u} [TopologicalSpace X]

/-- The intersection of the members of the cover with the indices of a tuple. -/
def inter (V : ι → Opens X) (i : CechSimplex ι) : Opens X :=
  ⨅ a, V (i.index a)

/-- An intersection lies in those of the tuples with fewer members. -/
theorem inter_le_inter (V : ι → Opens X) {i j : CechSimplex ι} (f : i ⟶ j) :
    i.inter V ≤ j.inter V :=
  le_iInf fun a => (iInf_le _ (f.1 a)).trans_eq (congrArg V (congrFun f.2 a))

/-- The Čech diagram of a cover: the intersections `V_{i_0} ∩ ⋯ ∩ V_{i_n}`. -/
def cech (V : ι → Opens X) : CechSimplex ι ⥤ OpenFam X where
  obj i := OpenFam.single.obj (i.inter V)
  map f := OpenFam.single.map (homOfLE (inter_le_inter V f))

/-- The inclusions of the intersections in an open that contains the cover. -/
def toTop {V : ι → Opens X} {U : Opens X} (hV : ∀ i, V i ≤ U) :
    cech V ⟶ (Functor.const (CechSimplex ι)).obj (OpenFam.single.obj U) where
  app i := OpenFam.single.map (homOfLE ((iInf_le _ 0).trans (hV _)))
  naturality _ _ _ := Subtype.ext (by funext a; rfl)

variable {S : Set (Opens X)}

/-- The intersections lie in the sieve that the cover generates. -/
def toSieve {V : ι → Opens X} (hV : ∀ i, V i ∈ S) : CechSimplex ι ⥤ OpenFam.Sieve S where
  obj i := ⟨i.inter V, V (i.index 0), hV _, iInf_le _ 0⟩
  map f := ⟨inter_le_inter V f⟩

/-- A tuple with one more entry in front. -/
def cons (a : ι) (i : CechSimplex ι) : CechSimplex ι :=
  ⟨i.dim + 1, Fin.cons a i.index⟩

/-- An entry in front of the two tuples of a morphism. -/
def consMap (a : ι) {i j : CechSimplex ι} (f : i ⟶ j) : i.cons a ⟶ j.cons a :=
  ⟨⟨Fin.cons 0 (Fin.succ ∘ f.1), fun b c h => by
    induction b using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ b =>
      induction c using Fin.cases with
      | zero => exact absurd h (by simp)
      | succ c => exact Fin.succ_le_succ_iff.2 (f.1.monotone (Fin.succ_le_succ_iff.1 h))⟩,
    funext fun b => by
      induction b using Fin.cases with
      | zero => rfl
      | succ b => exact congrFun f.2 b⟩

/-- The functor that puts an entry in front of every tuple. -/
def consFunctor (a : ι) : CechSimplex ι ⥤ CechSimplex ι where
  obj i := i.cons a
  map f := consMap a f
  map_id i := Subtype.ext (OrderHom.ext _ _ (funext fun b => by
    induction b using Fin.cases <;> rfl))
  map_comp f g := Subtype.ext (OrderHom.ext _ _ (funext fun b => by
    induction b using Fin.cases <;> rfl))

/-- **The Čech nerve of a cover is cofinal in the sieve that the cover generates.** -/
theorem isCofinal_toSieve {V : ι → Opens X} (hV : ∀ i, V i ∈ S) (hS : ∀ W ∈ S, ∃ i, W ≤ V i) :
    InfinityCat.IsCofinal (nerveMap (toSieve hV)) := by
  refine isCofinal_nerveMap_of_isContractible.{0, u} _ fun W => ?_
  obtain ⟨W', hW', hle⟩ := W.exists_le
  obtain ⟨a, ha⟩ := hS W' hW'
  have hcons {i : CechSimplex ι} (h : W.open' ≤ i.inter V) : W.open' ≤ (i.cons a).inter V :=
    le_iInf fun b => by
      induction b using Fin.cases with
      | zero => exact hle.trans ha
      | succ b => exact h.trans (iInf_le _ b)
  let F : StructuredArrow W (toSieve hV) ⥤ StructuredArrow W (toSieve hV) :=
    { obj z := StructuredArrow.mk (Y := z.right.cons a) ⟨hcons z.hom.down⟩
      map f := StructuredArrow.homMk (consMap a f.right) (Subsingleton.elim _ _)
      map_id z := StructuredArrow.ext _ _ ((consFunctor a).map_id _)
      map_comp f g := StructuredArrow.ext _ _ ((consFunctor a).map_comp f.right g.right) }
  let α : F ⟶ 𝟭 _ :=
    { app z := StructuredArrow.homMk ⟨Fin.succOrderEmb _ |>.toOrderHom, rfl⟩ (Subsingleton.elim _ _)
      naturality z z' f := StructuredArrow.ext _ _ (Subtype.ext rfl) }
  let β : F ⟶ (Functor.const _).obj (StructuredArrow.mk (Y := (⟨0, fun _ => a⟩ : CechSimplex ι))
      ⟨le_iInf fun _ => hle.trans ha⟩) :=
    { app z := StructuredArrow.homMk ⟨⟨fun _ => 0, fun _ _ _ => le_rfl⟩, rfl⟩
        (Subsingleton.elim _ _)
      naturality z z' f := StructuredArrow.ext _ _ (Subtype.ext rfl) }
  exact isContractible_nerve_of_span α β

end CechSimplex

variable {X : Type u} [TopologicalSpace X]

/-- The inclusions of the opens of a sieve in an open lie over the identity. -/
theorem nerveHomotopy_toTop_comp_proj {S : Set (Opens X)} {U : Opens X} (hS : ∀ W ∈ S, W ≤ U) :
    nerveHomotopy (OpenFam.toTop hS) ≫ OpenFam.proj X = SSet.const (NFin.pt 1) := by
  have h : transformationFunctor (OpenFam.toTop hS) ⋙ OpenFam.index X =
      (Functor.const _).obj (FinPtd.of 1) := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨i, W⟩
      fin_cases i <;> rfl
    · rintro ⟨i, W⟩ ⟨j, W'⟩ ⟨f, g⟩
      fin_cases i <;> fin_cases j
      · exact heq_of_eq rfl
      · exact heq_of_eq rfl
      · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
      · exact heq_of_eq rfl
  ext n σ
  exact congrArg (fun G => (SimplexCategory.toCat.map
    (stdSimplex.objEquiv σ.2)).toFunctor.prod' σ.1 ⋙ G) h

/-- **Factorization algebras by the Čech nerves of Weiss covers.**  Codescent says that, for every
cover of an open `U` by opens `V_i` such that each finite subset of `U` lies in one of them, `A(U)`
is the colimit of the values `A(V_{i_0} ∩ ⋯ ∩ V_{i_n})` over the simplices of the Čech nerve. -/
theorem isFactorizationAlgebra_iff_cech (C : SymmetricMonoidalInfinityCategory.{u})
    (A : nerve (OpenFam X) ⟶ C.total) :
    IsFactorizationAlgebra C A ↔ IsOperadMap (OpenFam.proj X) C.proj A ∧
      (∀ (U : OpenFam X) (hU : Pairwise fun a a' => Disjoint (U.mem a : Set X) (U.mem a')),
        IsCoCartesianEdge C.proj (A.app _ (ComposableArrows.mk₁ (U.toUnion hU)))) ∧
      ∀ (U : Opens X) (ι : Type u) (V : ι → Opens X) (hV : ∀ i, V i ≤ U),
        (∀ t : Finset X, (t : Set X) ⊆ U → ∃ i, (t : Set X) ⊆ V i) →
        ∃ (h : nerve (CechSimplex ι) ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u}))
          (c : (underlying C.proj : SSet.{u}) _⦋0⦌),
          h ≫ (underlying C.proj).ι = nerveHomotopy (CechSimplex.toTop hV) ≫ A ∧
            c.1 = A.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (OpenFam.single.obj U)) ∧
            IsColimitCocone h c := by
  have hp := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre C.proj _
  refine and_congr_right fun hA => and_congr_right fun _ => ⟨fun H U ι V hV hW => ?_,
    fun H U S hS hW => ?_⟩
  · have hS : ∀ W ∈ Set.range V, W ≤ U := by
      rintro _ ⟨i, rfl⟩
      exact hV i
    obtain ⟨h, c, h₁, h₂, h₃⟩ := H U (Set.range V) hS fun t ht => by simpa using hW t ht
    have hr (i) : V i ∈ Set.range V := ⟨i, rfl⟩
    refine ⟨nerveMap (CechSimplex.toSieve hr) ▷ Δ[1] ≫ h, c, ?_, h₂,
      ((CechSimplex.isCofinal_toSieve hr ?_).isColimitCocone_precomp_iff h₃.1).2 h₃⟩
    · rw [Category.assoc, h₁, ← Category.assoc, whiskerRight_nerveMap_comp_nerveHomotopy]
      rfl
    · rintro _ ⟨i, rfl⟩
      exact ⟨i, le_rfl⟩
  · obtain ⟨h, c, h₁, h₂, h₃⟩ := H U S Subtype.val (fun i => hS _ i.2) fun t ht => by
      simpa using hW t ht
    have hr (i : S) : i.1 ∈ S := i.2
    have hc : (nerveHomotopy (OpenFam.toTop hS) ≫ A) ≫ C.proj = SSet.const (NFin.pt 1) := by
      rw [Category.assoc, hA.1, nerveHomotopy_toTop_comp_proj]
    let k : nerve (OpenFam.Sieve S) ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u}) :=
      Subcomplex.lift _ (range_le_fibre C.proj _ _ hc)
    have hk : nerveMap (CechSimplex.toSieve hr) ▷ Δ[1] ≫ k = h := by
      rw [← cancel_mono (underlying C.proj).ι, h₁, Category.assoc, Subcomplex.lift_ι,
        ← Category.assoc, whiskerRight_nerveMap_comp_nerveHomotopy]
      rfl
    refine ⟨k, c, Subcomplex.lift_ι _ _, h₂, ?_⟩
    have hk₁ : ι₁ ≫ k = SSet.const c := by
      rw [← cancel_mono (underlying C.proj).ι, Category.assoc, Subcomplex.lift_ι,
        ι₁_nerveHomotopy_assoc, nerveMap_const, const_comp]
      exact (const_comp _ A).trans (congrArg SSet.const h₂.symm)
    have hf := CechSimplex.isCofinal_toSieve hr fun W hW => ⟨⟨W, hW⟩, le_rfl⟩
    exact (hf.isColimitCocone_precomp_iff hk₁).1 (hk ▸ h₃)

end FactorizationHomology.Checks
