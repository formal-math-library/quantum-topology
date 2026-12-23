import Canon.Bridge.Proofs.FactorizationHomology.Finality.OverSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalCofinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinal

/-!
# Enlargements of mapping simplices

A mapping simplex contains only the pairs whose second simplex lies in the value at the first
vertex of the first.  A larger part of the product with the same values over the vertices, closed
under raising the first simplex along a simplex of the index, is weakly equivalent to it, as over
every simplex both retract onto the value at the last vertex.  So its projection is cofinal as
soon as that of the mapping simplex is a weak equivalence on fibres.

## Main results

* `SSet.mappingSimplex.isWeakEquivalence_homOfLE`
* `SSet.mappingSimplex.isCofinal_snd_of_enlargement`

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet.mappingSimplex

variable {T K S : SSet.{u}}

/-- Raising the first simplex along a simplex of the index keeps membership in a part of the
product. -/
def IsRaisable (A : (T ⊗ K).Subcomplex) : Prop :=
  ∀ {n : ℕ} (t : T _⦋n⦌) {m : SimplexCategoryᵒᵖ} (θ θ' : m.unop ⟶ ⦋n⦌)
    (_ : ∀ i, θ.toOrderHom i ≤ θ'.toOrderHom i) (x : K.obj m),
    ((T.map θ.op t, x) : (T ⊗ K).obj m) ∈ A.obj m →
      ((T.map θ'.op t, x) : (T ⊗ K).obj m) ∈ A.obj m

/-- Over the vertices the members of a part of the product lie in a family. -/
def IsBoundedBy (A : (T ⊗ K).Subcomplex) (F : T _⦋0⦌ → K.Subcomplex) : Prop :=
  ∀ (m : SimplexCategoryᵒᵖ) (v : T _⦋0⦌) (x : K.obj m),
    ((T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v, x) : (T ⊗ K).obj m) ∈ A.obj m →
      x ∈ (F v).obj m

variable {F : T _⦋0⦌ → K.Subcomplex}

theorem isBoundedBy_mappingSimplex : IsBoundedBy (mappingSimplex F) F := fun m v x hx ↦ by
  have h : x ∈ (F (T.map (SimplexCategory.const ⦋0⦌ m.unop 0).op
      (T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v))).obj m := hx 0
  rwa [← T.map_comp_apply, ← op_comp,
    Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), op_id, T.map_id_apply] at h

theorem isRaisable_mappingSimplex (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e)) :
    IsRaisable (mappingSimplex F) := fun {n} t {m} θ θ' hθ x hx i ↦ by
  have key : ∀ (g : m.unop ⟶ ⦋n⦌) (j : Fin (m.unop.len + 1)),
      T.map (SimplexCategory.const ⦋0⦌ m.unop j).op (T.map g.op t) =
        T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (g.toOrderHom j)).op t := fun g j ↦ by
    rw [← T.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
  show x ∈ (F (T.map _ (T.map θ'.op t))).obj m
  have h : x ∈ (F (T.map _ (T.map θ.op t))).obj m := hx i
  rw [key] at h ⊢
  let d := SimplexCategory.mkOfLe _ _ (hθ i)
  have := le_vertex (m := op ⦋1⦌) hF (T.map d.op t) (1 : Fin 2) m
  rw [← T.map_comp_apply, ← T.map_comp_apply, ← op_comp, ← op_comp,
    SimplexCategory.const_comp, SimplexCategory.const_comp] at this
  exact this h

variable {A : (T ⊗ K).Subcomplex}

/-- A map to a simplex raised to the last vertex where a time is `1`. -/
def raiseHom {m : SimplexCategory} {n : ℕ} (θ : m ⟶ ⦋n⦌) (e : m ⟶ ⦋1⦌) : m ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i ↦ if e.toOrderHom i = 0 then θ.toOrderHom i else Fin.last n
      monotone' := fun i j hij ↦ by
        have h₁ := e.toOrderHom.monotone hij
        show ite _ _ _ ≤ ite _ _ _
        by_cases hj : e.toOrderHom j = 0
        · rw [if_pos hj, if_pos (le_antisymm (h₁.trans hj.le) (Fin.zero_le _))]
          exact θ.toOrderHom.monotone hij
        · rw [if_neg hj]
          exact Fin.le_last _ }

theorem raiseHom_apply {m : SimplexCategory} {n : ℕ} (θ : m ⟶ ⦋n⦌) (e : m ⟶ ⦋1⦌)
    (i : Fin (m.len + 1)) : (raiseHom θ e).toOrderHom i =
      if e.toOrderHom i = 0 then θ.toOrderHom i else Fin.last n :=
  rfl

theorem le_raiseHom {m : SimplexCategory} {n : ℕ} (θ : m ⟶ ⦋n⦌) (e : m ⟶ ⦋1⦌)
    (i : Fin (m.len + 1)) : θ.toOrderHom i ≤ (raiseHom θ e).toOrderHom i := by
  rw [raiseHom_apply]
  split_ifs
  exacts [le_rfl, Fin.le_last _]

theorem raiseHom_eq_left {m : SimplexCategory} {n : ℕ} (θ : m ⟶ ⦋n⦌) (e : m ⟶ ⦋1⦌)
    (he : ∀ i, e.toOrderHom i = 0) : raiseHom θ e = θ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
    (raiseHom_apply θ e i).trans (if_pos (he i))))

theorem raiseHom_eq_last {m : SimplexCategory} {n : ℕ} (θ : m ⟶ ⦋n⦌) (e : m ⟶ ⦋1⦌)
    (he : ∀ i, e.toOrderHom i = 1) : raiseHom θ e = SimplexCategory.const m _ (Fin.last n) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
    (raiseHom_apply θ e i).trans (if_neg (by simp [he i]))))

theorem comp_raiseHom {m m' : SimplexCategory} {n : ℕ} (φ : m' ⟶ m) (θ : m ⟶ ⦋n⦌)
    (e : m ⟶ ⦋1⦌) : φ ≫ raiseHom θ e = raiseHom (φ ≫ θ) (φ ≫ e) :=
  rfl

/-- Simplices of a part of a product over a simplex of the index agree with the same times and
second components. -/
theorem overSimplex_ext {n : ℕ} {t : T _⦋n⦌} {m : SimplexCategoryᵒᵖ}
    {w w' : (overSimplex (A.ι ≫ fst T K) t : SSet.{u}).obj m} (h₁ : w.1.1 = w'.1.1)
    (h₂ : w.1.2.1.2 = w'.1.2.1.2) : w = w' :=
  Subtype.ext (Prod.ext h₁ (Subtype.ext (Prod.ext
    (w.2.symm.trans ((congrArg (fun p ↦ T.map (stdSimplex.objEquiv p).op t) h₁).trans w'.2)) h₂)))

/-- The last vertex of a simplex of the index. -/
abbrev lastPoint {n : ℕ} (t : T _⦋n⦌) : T _⦋0⦌ :=
  T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op t

theorem map_const_last {n : ℕ} (t : T _⦋n⦌) (m : SimplexCategoryᵒᵖ) :
    T.map (SimplexCategory.const m.unop ⦋n⦌ (Fin.last n)).op t =
      T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (lastPoint t) := by
  rw [← T.map_comp_apply, ← op_comp]
  rfl

theorem map_mem_of_le (hA : IsRaisable A) {n : ℕ} (t : T _⦋n⦌) {m : SimplexCategoryᵒᵖ}
    (z : (overSimplex (A.ι ≫ fst T K) t : SSet.{u}).obj m) (g : m.unop ⟶ ⦋n⦌)
    (hg : ∀ i, (stdSimplex.objEquiv z.1.1).toOrderHom i ≤ g.toOrderHom i) :
    ((T.map g.op t, z.1.2.1.2) : (T ⊗ K).obj m) ∈ A.obj m := by
  refine hA t _ g hg _ ?_
  rw [z.2]
  exact z.1.2.2

/-- The value at the last vertex, over a simplex of the index. -/
def lastInclusion (hle : mappingSimplex F ≤ A) {n : ℕ} (t : T _⦋n⦌) :
    (F (lastPoint t) : SSet.{u}) ⟶ (overSimplex (A.ι ≫ fst T K) t : SSet.{u}) :=
  Subcomplex.lift (lift (const (stdSimplex.objEquiv.symm
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))))
      (fibre F (lastPoint t) ≫ Subcomplex.homOfLE hle)) (by
    rintro m - ⟨x, rfl⟩
    show T.map _ t = T.map _ (lastPoint t)
    rw [← T.map_comp_apply, ← op_comp]
    rfl)

/-- The retraction onto the value at the last vertex. -/
def lastRetraction (hA : IsRaisable A) (hAF : IsBoundedBy A F) {n : ℕ} (t : T _⦋n⦌) :
    (overSimplex (A.ι ≫ fst T K) t : SSet.{u}) ⟶ (F (lastPoint t) : SSet.{u}) :=
  Subcomplex.lift ((overSimplex (A.ι ≫ fst T K) t).ι ≫ snd _ _ ≫ A.ι ≫ snd T K) (by
    rintro m - ⟨z, rfl⟩
    refine hAF m _ z.1.2.1.2 ?_
    rw [← map_const_last]
    exact map_mem_of_le hA t z _ fun _ ↦ Fin.le_last _)

/-- The simplices of a part over a simplex of the index, raised along a time. -/
def raiseSimplex (hA : IsRaisable A) {n : ℕ} (t : T _⦋n⦌) {m : SimplexCategoryᵒᵖ}
    (z : (overSimplex (A.ι ≫ fst T K) t : SSet.{u}).obj m) (e : (Δ[1] : SSet.{u}).obj m) :
    (overSimplex (A.ι ≫ fst T K) t : SSet.{u}).obj m :=
  ⟨(stdSimplex.objEquiv.symm (raiseHom (stdSimplex.objEquiv z.1.1) (stdSimplex.objEquiv e)),
    ⟨(T.map (raiseHom (stdSimplex.objEquiv z.1.1) (stdSimplex.objEquiv e)).op t, z.1.2.1.2),
      map_mem_of_le hA t z _ (le_raiseHom _ _)⟩), by
    show T.map (stdSimplex.objEquiv (stdSimplex.objEquiv.symm _)).op t = _
    rw [Equiv.apply_symm_apply]
    rfl⟩

/-- The homotopy raising the simplices to the last vertex. -/
def raiseHomotopy (hA : IsRaisable A) {n : ℕ} (t : T _⦋n⦌) :
    (overSimplex (A.ι ≫ fst T K) t : SSet.{u}) ⊗ Δ[1] ⟶
      (overSimplex (A.ι ≫ fst T K) t : SSet.{u}) where
  app _ := ↾fun w ↦ raiseSimplex hA t w.1 w.2
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun w ↦
    overSimplex_ext
      (w := raiseSimplex hA t ((overSimplex (A.ι ≫ fst T K) t : SSet.{u}).map φ w.1)
        ((Δ[1] : SSet.{u}).map φ w.2))
      (w' := (overSimplex (A.ι ≫ fst T K) t : SSet.{u}).map φ (raiseSimplex hA t w.1 w.2))
      (congrArg stdSimplex.objEquiv.symm (comp_raiseHom φ.unop _ _).symm) rfl

/-- Over a simplex of the index, an enlargement retracts onto the value at the last vertex. -/
theorem isWeakEquivalence_lastInclusion (hle : mappingSimplex F ≤ A) (hA : IsRaisable A)
    (hAF : IsBoundedBy A F) {n : ℕ} (t : T _⦋n⦌) :
    Canon.IsWeakEquivalence (lastInclusion hle t) := by
  have hra : lastInclusion hle t ≫ lastRetraction hA hAF t = 𝟙 _ :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ rfl
  have h₀ : ι₀ ≫ raiseHomotopy hA t = 𝟙 _ :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      overSimplex_ext
        (w := raiseSimplex hA t z ((ι₀ : (overSimplex (A.ι ≫ fst T K) t : SSet.{u}) ⟶ _).app m z).2)
        (w' := z)
        ((congrArg stdSimplex.objEquiv.symm
        (raiseHom_eq_left _ _ fun _ ↦ rfl)).trans (Equiv.symm_apply_apply _ _)) rfl
  have h₁ : ι₁ ≫ raiseHomotopy hA t = lastRetraction hA hAF t ≫ lastInclusion hle t :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      overSimplex_ext
        (w := raiseSimplex hA t z ((ι₁ : (overSimplex (A.ι ≫ fst T K) t : SSet.{u}) ⟶ _).app m z).2)
        (w' := (lastInclusion hle t).app m ((lastRetraction hA hAF t).app m z))
        (congrArg stdSimplex.objEquiv.symm (raiseHom_eq_last _ _ fun _ ↦ rfl)) rfl
  exact .of_isHomotopic (g := lastRetraction hA hAF t) (.of_eq hra)
    (.symm (.of_homotopy (raiseHomotopy hA t) h₀ h₁))

/-- An enlargement of a mapping simplex is weakly equivalent to it. -/
theorem isWeakEquivalence_homOfLE (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e))
    (hle : mappingSimplex F ≤ A) (hA : IsRaisable A) (hAF : IsBoundedBy A F) :
    Canon.IsWeakEquivalence (Subcomplex.homOfLE hle) := by
  refine Canon.IsWeakEquivalence.of_overSimplex _ (A.ι ≫ fst T K) fun {n} t ↦ ?_
  have e : lastInclusion le_rfl t ≫ overSimplexMap (Subcomplex.homOfLE hle) (A.ι ≫ fst T K) t =
      lastInclusion hle t := rfl
  exact (isWeakEquivalence_lastInclusion le_rfl (isRaisable_mappingSimplex hF)
    isBoundedBy_mappingSimplex t).comp_iff_right.1
      (e ▸ isWeakEquivalence_lastInclusion hle hA hAF t)

/-- The base change of a part of a product over the second factor. -/
def baseChangePartIso (A : (T ⊗ K).Subcomplex) {W : SSet.{u}} (ω : W ⟶ S) (p : K ⟶ S) :
    (baseChange.complex ω ((A.ι ≫ snd T K) ≫ p) : SSet.{u}) ≅
      (A.preimage (T ◁ ((baseChange.complex ω p).ι ≫ fst K W)) : SSet.{u}) where
  hom :=
    { app := fun _ ↦ ↾fun z ↦ ⟨(z.1.1.1.1, ⟨(z.1.1.1.2, z.1.2), z.2⟩), z.1.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun z ↦ ⟨(⟨(z.1.1, z.1.2.1.1), z.2⟩, z.1.2.1.2), z.1.2.2⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The projection of an enlargement of a mapping simplex of right fibrations over a
quasicategory is cofinal if that of the mapping simplex is a weak equivalence on fibres. -/
theorem isCofinal_snd_of_enlargement [Quasicategory S] {p : K ⟶ S} (hp : IsRightFibration_o p)
    (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e))
    (hFp : ∀ t, IsRightFibration_o ((F t).ι ≫ p))
    (hfib : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, Canon.IsWeakEquivalence
      ((mappingSimplex fun t ↦ (F t).preimage (vertexFibre p s).ι).ι ≫ snd T _))
    (hle : mappingSimplex F ≤ A) (hA : IsRaisable A) (hAF : IsBoundedBy A F) :
    IsCofinal (A.ι ≫ snd T K) := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ :=
    exists_finalFactorisation_over hp (A.ι ≫ snd T K) fun s ↦ by
      let ω := coconeSpace_o.apex s
      let b := (baseChange.complex ω p).ι ≫ fst K _
      let F₁ := fun t ↦ (F t).preimage b
      let F₀ := fun t ↦ (F t).preimage (vertexFibre p s).ι
      let j := baseChange.fibreInclusion ω (coconeSpace_o.constantCocone_apex s) p
      have hle₀ : ∀ t, F₀ t ≤ (F₁ t).preimage j := fun _ _ _ h ↦ h
      have hmap := isWeakEquivalence_map hle₀ (fun e _ _ h ↦ hF e _ h) (fun e _ _ h ↦ hF e _ h)
        fun t ↦ isWeakEquivalence_fibreInclusion_subcomplex (F t) (hFp t) s _ rfl
      have h₁ : Canon.IsWeakEquivalence ((mappingSimplex F₁).ι ≫ snd T _) := by
        refine hmap.comp_iff_right.1 ?_
        rw [show map hle₀ ≫ (mappingSimplex F₁).ι ≫ snd T _ =
          ((mappingSimplex F₀).ι ≫ snd T _) ≫ j from rfl]
        exact (hfib s).comp (coconeSpace_o.isWeakEquivalence_fibreInclusion s hp)
      let A₁ := A.preimage (T ◁ b)
      have hle₁ : mappingSimplex F₁ ≤ A₁ := fun m z hz ↦ hle m hz
      have hA₁ : IsRaisable A₁ := fun t _ θ θ' hθ x hx ↦ hA t θ θ' hθ (b.app _ x) hx
      have hAF₁ : IsBoundedBy A₁ F₁ := fun m v x hx ↦ hAF m v (b.app _ x) hx
      have hF₁ : ∀ e : T _⦋1⦌, F₁ (T.δ 1 e) ≤ F₁ (T.δ 0 e) := fun e _ _ h ↦ hF e _ h
      have hj : Canon.IsWeakEquivalence (Subcomplex.homOfLE hle₁) :=
        isWeakEquivalence_homOfLE (F := F₁) (A := A₁) hF₁ hle₁ hA₁ hAF₁
      have h₂ : Canon.IsWeakEquivalence (A₁.ι ≫ snd T _) := by
        refine hj.comp_iff_right.1 ?_
        rw [← Category.assoc, Subcomplex.homOfLE_ι]
        exact h₁
      have e : baseChange.map ω (π := (A.ι ≫ snd T K) ≫ p) (A.ι ≫ snd T K) rfl =
          (baseChangePartIso A ω p).hom ≫ A₁.ι ≫ snd T _ := rfl
      rw [e]
      exact (Canon.IsWeakEquivalence.of_isIso (baseChangePartIso A ω p).hom).comp h₂
  exact isCofinal_of_factorisation hi ht htq hiq

end SSet.mappingSimplex

end
