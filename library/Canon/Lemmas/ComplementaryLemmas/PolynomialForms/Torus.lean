import Canon.AlgebraicTopology.SimplicialSet.Pointed
import Canon.Lemmas.ComplementaryLemmas.PolynomialForms.Products
import Mathlib.Algebra.CharP.Algebra

/-!
# Forms on the torus and on a join of spheres

On the torus there are two closed one-forms whose product is not exact. On the join at a point of
two circles and a two-sphere, every product of two closed one-forms is exact.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.PolynomialForm Opposite Simplicial

noncomputable section

namespace ComplementaryLemmas.PolynomialForms

variable {K : Type u} [CommRing K] [Algebra ℚ K]

/-- If a cocycle on `X` has the value one on a loop, then the product of its pullbacks along the two
projections of `X × X` is not exact. -/
theorem forall_ne_oneForm_mul [Nontrivial K] {X : SSet.{u}} (w : X ⟶ vertexFunctions K) {e : X _⦋1⦌}
    (he : X.δ 0 e = X.δ 1 e) (hw : (w.app _ e).1 1 = 1)
    (z : families ((functions K).obj (op (X ⊗ X)))) :
    allD ((functions K).obj (op (X ⊗ X))) z.1 ≠
      (oneForm (fst X X ≫ w) * oneForm (snd X X ≫ w)).1 := by
  intro hz
  have h₀ : X.δ 0 (X.σ 1 e) = X.δ 2 (X.σ 0 e) :=
    (X.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e).trans
      ((congrArg (X.σ 0) he).trans
        (X.δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) Fin.zero_lt_one e).symm)
  have hs (i : Fin 2) (j : Fin 3) : (w.app _ (X.σ i e)).1 j =
      (w.app _ e).1 ((SimplexCategory.σ i).toOrderHom j) -
        (w.app _ e).1 ((SimplexCategory.σ i).toOrderHom 0) :=
    congrArg (fun c : (vertexFunctions K) _⦋2⦌ => c.1 j) (SSet.σ_naturality_apply w i e)
  have h := sub_eq_sub_of_d_eq (s := ((X.σ 1 e, X.σ 0 e) : (X ⊗ X) _⦋2⦌))
    (t := ((X.σ 0 e, X.σ 1 e) : (X ⊗ X) _⦋2⦌)) hz
    (Prod.ext h₀ ((X.δ_comp_σ_self_apply 0 e).trans (X.δ_comp_σ_succ_apply 1 e).symm))
    (Prod.ext ((X.δ_comp_σ_self_apply 1 e).trans (X.δ_comp_σ_succ_apply 0 e).symm)
      ((X.δ_comp_σ_succ_apply 0 e).trans (X.δ_comp_σ_self_apply 1 e).symm))
    (Prod.ext ((X.δ_comp_σ_succ_apply 1 e).trans (X.δ_comp_σ_self_apply 0 e).symm) h₀.symm)
  have h₁ (i : Fin 2) (j : Fin 3) (k : Fin 2) (hk : (SimplexCategory.σ i).toOrderHom j = k) :
      (w.app _ (X.σ i e)).1 j = (w.app _ e).1 k := by
    have h' : (SimplexCategory.σ i).toOrderHom (0 : Fin 3) = (0 : Fin 2) := by fin_cases i <;> rfl
    rw [hs, h', hk]
    exact (congrArg _ (w.app _ e).2).trans (sub_zero _)
  change (w.app _ (X.σ 1 e)).1 1 * (w.app _ (X.σ 0 e)).1 2 -
    (w.app _ (X.σ 1 e)).1 2 * (w.app _ (X.σ 0 e)).1 1 =
    (w.app _ (X.σ 0 e)).1 1 * (w.app _ (X.σ 1 e)).1 2 -
    (w.app _ (X.σ 0 e)).1 2 * (w.app _ (X.σ 1 e)).1 1 at h
  rw [h₁ 1 1 1 rfl, h₁ 0 2 1 rfl, h₁ 1 2 1 rfl, h₁ 0 1 0 rfl, (w.app _ e).2, hw] at h
  have := algebraRat.charZero K
  exact two_ne_zero (α := K) (by linear_combination h)

/-! ### Simplices of pushouts and of joins -/

/-- If the union of the images of two maps is `A` and the inclusion of `A` has a section, then every
simplex is in one of the images. -/
theorem exists_app_eq_or {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (r : Z ⟶ (Subfunctor.range f ⊔ Subfunctor.range g : Z.Subcomplex))
    (hr : r ≫ Subfunctor.ι _ = 𝟙 Z) (k : SimplexCategoryᵒᵖ) (z : Z.obj k) :
    (∃ x, f.app k x = z) ∨ ∃ y, g.app k y = z := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hr k) z
  change (r.app k z).1 = z at h
  obtain ⟨x, hx⟩ | ⟨y, hy⟩ := (r.app k z).2
  · exact Or.inl ⟨x, hx.trans h⟩
  · exact Or.inr ⟨y, hy.trans h⟩

/-- Every simplex of a pushout of simplicial sets comes from one of the two sides. -/
theorem pushout_cases {A X Y : SSet.{u}} (f : A ⟶ X) (g : A ⟶ Y) (k : SimplexCategoryᵒᵖ)
    (z : (pushout f g).obj k) :
    (∃ x, (pushout.inl f g).app k x = z) ∨ ∃ y, (pushout.inr f g).app k y = z := by
  refine exists_app_eq_or _ _ (pushout.desc
    (SSet.Subcomplex.lift (pushout.inl f g) le_sup_left)
    (SSet.Subcomplex.lift (pushout.inr f g) le_sup_right) ?_) ?_ k z
  · rw [← cancel_mono (Subfunctor.ι _), Category.assoc, Category.assoc]
    exact pushout.condition
  · refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, Category.comp_id]
      rfl
    · rw [pushout.inr_desc_assoc, Category.comp_id]
      rfl

/-- Every simplex of the join at a point of two pointed simplicial sets comes from one of them. -/
theorem coprod_cases (X Y : PointedSSet.{u}) (k : SimplexCategoryᵒᵖ) (z : (X ⨿ Y).right.obj k) :
    (∃ x, (coprod.inl : X ⟶ X ⨿ Y).right.app k x = z) ∨
      ∃ y, (coprod.inr : Y ⟶ X ⨿ Y).right.app k y = z := by
  let i := SSet.Subcomplex.lift (coprod.inl : X ⟶ X ⨿ Y).right (B := Subfunctor.range
    (coprod.inl : X ⟶ X ⨿ Y).right ⊔ Subfunctor.range (coprod.inr : Y ⟶ X ⨿ Y).right) le_sup_left
  let j := SSet.Subcomplex.lift (coprod.inr : Y ⟶ X ⨿ Y).right (B := Subfunctor.range
    (coprod.inl : X ⟶ X ⨿ Y).right ⊔ Subfunctor.range (coprod.inr : Y ⟶ X ⨿ Y).right) le_sup_right
  have hj : Y.hom ≫ j = X.hom ≫ i := by
    rw [← cancel_mono (Subfunctor.ι _), Category.assoc, Category.assoc]
    exact (Under.w coprod.inr).trans (Under.w coprod.inl).symm
  let r : X ⨿ Y ⟶ Under.mk (X.hom ≫ i) := coprod.desc (Under.homMk i) (Under.homMk j hj)
  let ι : Under.mk (X.hom ≫ i) ⟶ X ⨿ Y := Under.homMk (Subfunctor.ι _)
    (Under.w (coprod.inl : X ⟶ X ⨿ Y))
  have h : r ≫ ι = 𝟙 _ := by
    refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_desc_assoc, Category.comp_id]
      rfl
    · rw [coprod.inr_desc_assoc, Category.comp_id]
      rfl
  exact exists_app_eq_or _ _ r.right (congrArg CommaMorphism.right h) k z

/-! ### Cocycles on spheres -/

omit [Algebra ℚ K]

/-- A simplicial set whose simplices come from two simplicial sets with proportional cocycles has
proportional cocycles. -/
theorem HasProportionalCocycles.of_cases {X Y Z : SSet.{u}} (hX : HasProportionalCocycles K X)
    (hY : HasProportionalCocycles K Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : ∀ (k : SimplexCategoryᵒᵖ) (z : Z.obj k), (∃ x, f.app k x = z) ∨ ∃ y, g.app k y = z) :
    HasProportionalCocycles K Z := by
  intro u v a s i j
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := h (op a) s
  · exact hX (f ≫ u) (f ≫ v) a x i j
  · exact hY (g ≫ u) (g ≫ v) a y i j

/-- If all cocycles are zero, then they are proportional. -/
theorem HasProportionalCocycles.of_eq_zero {X : SSet.{u}} (h : ∀ (u : X ⟶ vertexFunctions K)
    (a : SimplexCategory) (s : X.obj (op a)) (j : Fin (a.len + 1)), (u.app (op a) s).1 j = 0) :
    HasProportionalCocycles K X := fun u v a s i j =>
  (congrArg₂ (· * ·) (h u a s i) (h v a s j)).trans
    (congrArg₂ (· * ·) (h u a s j) (h v a s i)).symm

/-- A cocycle on a point is zero. -/
theorem cocycle_point (u : 𝟙_ SSet.{u} ⟶ vertexFunctions K) (a : SimplexCategory)
    (s : (𝟙_ SSet.{u}).obj (op a)) (j : Fin (a.len + 1)) : (u.app (op a) s).1 j = 0 := by
  have h := cocycle_map u (SimplexCategory.isTerminalZero.from a) PUnit.unit j
  rw [Subsingleton.elim (α := Fin 1) ((SimplexCategory.isTerminalZero.from a).toOrderHom j)
    ((SimplexCategory.isTerminalZero.from a).toOrderHom 0), sub_self] at h
  exact h

/-- The interval has proportional cocycles. -/
theorem hasProportionalCocycles_interval : HasProportionalCocycles K Δ[1] := by
  intro u v a s i j
  have hs : Δ[1].map (SSet.stdSimplex.objEquiv s).op (SSet.yonedaEquiv (𝟙 Δ[1])) = s := by
    rw [SSet.stdSimplex.map_objEquiv_op_apply, Equiv.symm_apply_apply]
    rfl
  have h (w : Δ[1] ⟶ vertexFunctions K) (l : Fin (a.len + 1)) := (congrArg
    (fun s => (w.app (op a) s).1 l) hs).symm.trans (cocycle_map w _ _ l)
  have key (c c' : Fin 2 → K) (p q r : Fin 2) :
      (c p - c r) * (c' q - c' r) = (c q - c r) * (c' p - c' r) := by
    fin_cases p <;> fin_cases q <;> fin_cases r <;> simp
  exact (congrArg₂ (· * ·) (h u i) (h v j)).trans
    ((key _ _ _ _ _).trans (congrArg₂ (· * ·) (h u j) (h v i)).symm)

/-- The circle has proportional cocycles. -/
theorem hasProportionalCocycles_circle :
    HasProportionalCocycles K PointedSSet.circle.{u}.right :=
  hasProportionalCocycles_interval.of_cases (.of_eq_zero cocycle_point) _ _ (pushout_cases _ _)

/-- The sphere `Δⁿ / ∂Δⁿ`, pointed at the image of the boundary. -/
def sphere (n : ℕ) : PointedSSet.{u} :=
  Under.mk (pushout.inr (SSet.boundary.{u} n).ι (toUnit (SSet.boundary.{u} n : SSet.{u})))

/-- A cocycle on a sphere of dimension at least two is zero. -/
theorem cocycle_sphere {n : ℕ} (hn : 2 ≤ n) (u : (sphere.{u} n).right ⟶ vertexFunctions K)
    (a : SimplexCategory) (s : (sphere.{u} n).right.obj (op a)) (j : Fin (a.len + 1)) :
    (u.app (op a) s).1 j = 0 := by
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := pushout_cases _ _ (op a) s
  · let e : Δ[n] _⦋1⦌ := Δ[n].map (SimplexCategory.mkOfLe 0 j j.zero_le).op x
    have he : e ∈ (SSet.boundary n).obj (op ⦋1⦌) := by
      rw [SSet.boundary_obj_eq_univ 1 n hn]
      exact Set.mem_univ e
    have h : (pushout.inl (SSet.boundary.{u} n).ι (toUnit _)).app (op ⦋1⦌) e =
        (pushout.inr (SSet.boundary.{u} n).ι (toUnit _)).app (op ⦋1⦌) PUnit.unit :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.condition
        (f := (SSet.boundary.{u} n).ι) (g := toUnit _)) (op ⦋1⦌)) ⟨e, he⟩
    refine (sub_zero _).symm.trans ((congrArg₂ (· - ·) rfl
      ((pushout.inl (SSet.boundary.{u} n).ι (toUnit _) ≫ u).app (op a) x).2.symm).trans ?_)
    refine (cocycle_map (pushout.inl _ _ ≫ u) (SimplexCategory.mkOfLe 0 j j.zero_le) x 1).symm.trans
      ((congrArg (fun s => (u.app (op ⦋1⦌) s).1 1) h).trans
        (cocycle_point (pushout.inr _ _ ≫ u) ⦋1⦌ PUnit.unit 1))
  · exact cocycle_point (pushout.inr _ _ ≫ u) a y j

/-- There is a cocycle on the circle with the value one on the loop. -/
theorem exists_cocycle_circle (K : Type u) [CommRing K] :
    ∃ (w : PointedSSet.circle.{u}.right ⟶ vertexFunctions K)
      (e : PointedSSet.circle.{u}.right _⦋1⦌),
      PointedSSet.circle.{u}.right.δ 0 e = PointedSSet.circle.{u}.right.δ 1 e ∧
        (w.app _ e).1 1 = 1 := by
  let c : (vertexFunctions K) _⦋1⦌ := ⟨fun j => if j = 0 then 0 else 1, rfl⟩
  let o : 𝟙_ SSet.{u} ⟶ vertexFunctions K :=
    { app := fun a => ↾fun _ => ⟨0, rfl⟩
      naturality := fun _ _ _ => by
        ext
        exact Subtype.ext (funext fun _ => (sub_self _).symm) }
  have h : (SSet.boundary.{u} 1).ι ≫ SSet.yonedaEquiv.symm c = toUnit _ ≫ o := by
    ext a s
    refine Subtype.ext (funext fun j => sub_eq_zero.2 ?_)
    have hj : SSet.stdSimplex.asOrderHom s.1 j = SSet.stdSimplex.asOrderHom s.1 0 := by
      refine by_contra fun hj => s.2 fun b => ?_
      by_cases hb : b = SSet.stdSimplex.asOrderHom s.1 j
      · exact ⟨j, hb.symm⟩
      · exact ⟨0, by omega⟩
    exact congrArg c.1 hj
  refine ⟨pushout.desc (SSet.yonedaEquiv.symm c) o h,
    (pushout.inl (SSet.boundary.{u} 1).ι (toUnit _)).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])),
    ?_, ?_⟩
  · have hv (v : Δ[1] _⦋0⦌) : (pushout.inl (SSet.boundary.{u} 1).ι (toUnit _)).app (op ⦋0⦌) v =
        (pushout.inr (SSet.boundary.{u} 1).ι (toUnit _)).app (op ⦋0⦌) PUnit.unit :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.condition
        (f := (SSet.boundary.{u} 1).ι) (g := toUnit _)) (op ⦋0⦌))
        ⟨v, by rw [SSet.boundary_obj_eq_univ 0 1]; exact Set.mem_univ v⟩
    exact (SSet.δ_naturality_apply _ 0 _).symm.trans
      ((hv _).trans ((hv _).symm.trans (SSet.δ_naturality_apply _ 1 _)))
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pushout.inl_desc (SSet.yonedaEquiv.symm c) o h) (op ⦋1⦌)) (SSet.yonedaEquiv (𝟙 Δ[1]))
    exact congrArg (fun c : (vertexFunctions K) _⦋1⦌ => c.1 1)
      (e.trans (SSet.yonedaEquiv_symm_app_id c))

/-! ### Finiteness -/

/-- A simplicial set whose simplices come from two simplicial sets with finitely many simplices in
each dimension has finitely many simplices in each dimension. -/
theorem finite_of_cases {X Y Z : SSet.{u}} (hX : ∀ k, Finite (X.obj k)) (hY : ∀ k, Finite (Y.obj k))
    (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : ∀ (k : SimplexCategoryᵒᵖ) (z : Z.obj k), (∃ x, f.app k x = z) ∨ ∃ y, g.app k y = z)
    (k : SimplexCategoryᵒᵖ) : Finite (Z.obj k) :=
  Finite.of_surjective (Sum.elim (f.app k) (g.app k)) fun z => (h k z).elim
    (fun ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩) fun ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩

/-- A sphere has finitely many simplices in each dimension. -/
theorem finite_sphere (n : ℕ) (k : SimplexCategoryᵒᵖ) : Finite ((sphere.{u} n).right.obj k) :=
  finite_of_cases (fun _ => inferInstance) (fun _ => inferInstanceAs (Finite PUnit)) _ _
    (pushout_cases _ _) k

/-- The torus has finitely many simplices in each dimension. -/
theorem finite_torus (k : SimplexCategoryᵒᵖ) :
    Finite ((PointedSSet.circle.{u}.right ⊗ PointedSSet.circle.{u}.right).obj k) :=
  have := finite_sphere.{u} 1 k
  inferInstanceAs (Finite ((sphere.{u} 1).right.obj k × (sphere.{u} 1).right.obj k))

/-- The join at a point of two circles and a two-sphere has finitely many simplices in each
dimension. -/
theorem finite_join (k : SimplexCategoryᵒᵖ) :
    Finite ((PointedSSet.circle.{u} ⨿ PointedSSet.circle.{u} ⨿ sphere.{u} 2).right.obj k) :=
  finite_of_cases (finite_sphere 1) (finite_of_cases (finite_sphere 1) (finite_sphere 2) _ _
    (coprod_cases _ _)) _ _ (coprod_cases _ _) k

/-! ### The torus and the join -/

/-- On the torus there are two closed one-forms whose product is not exact. -/
theorem exists_mul_ne_d_torus (K : Type u) [Field K] [CharZero K] :
    let A := (cosimplicialForms.obj ((functions K).obj
      (op (PointedSSet.circle.{u}.right ⊗ PointedSSet.circle.{u}.right)))).obj
    ∃ x ∈ A.deg (-1), ∃ y ∈ A.deg (-1), A.d x = 0 ∧ A.d y = 0 ∧ ∀ z, A.d z ≠ x * y := by
  obtain ⟨w, e, he, hw⟩ := exists_cocycle_circle K
  exact ⟨_, oneForm_mem_familyDeg (fst _ _ ≫ w), _, oneForm_mem_familyDeg (snd _ _ ≫ w),
    Subtype.ext (allD_oneForm _), Subtype.ext (allD_oneForm _),
    fun z hz => forall_ne_oneForm_mul w he hw z (congrArg Subtype.val hz)⟩

/-- On the join at a point of two circles and a two-sphere, every product of two closed one-forms is
exact. -/
theorem exists_d_eq_mul_join (K : Type u) [Field K] [CharZero K] :
    let A := (cosimplicialForms.obj ((functions K).obj
      (op (PointedSSet.circle.{u} ⨿ PointedSSet.circle.{u} ⨿ sphere.{u} 2).right))).obj
    ∀ x ∈ A.deg (-1), ∀ y ∈ A.deg (-1), A.d x = 0 → A.d y = 0 →
      ∃ z ∈ A.deg (-1), A.d z = x * y := by
  intro A x hx y hy hdx hdy
  have h : HasProportionalCocycles K
      (PointedSSet.circle.{u} ⨿ PointedSSet.circle.{u} ⨿ sphere.{u} 2).right :=
    hasProportionalCocycles_circle.of_cases (hasProportionalCocycles_circle.of_cases
      (.of_eq_zero (cocycle_sphere le_rfl)) _ _ (coprod_cases _ _)) _ _ (coprod_cases _ _)
  exact h.exists_d_eq_mul hx hy hdx hdy

/-- The algebras of forms on the torus and on the join of two circles and a two-sphere are not
isomorphic. -/
theorem isEmpty_iso_torus_join (K : Type u) [Field K] [CharZero K] :
    IsEmpty (cosimplicialForms.obj ((functions K).obj
      (op (PointedSSet.circle.{u}.right ⊗ PointedSSet.circle.{u}.right))) ≅
        cosimplicialForms.obj ((functions K).obj
          (op (PointedSSet.circle.{u} ⨿ PointedSSet.circle.{u} ⨿ sphere.{u} 2).right))) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, hx, y, hy, hdx, hdy, h⟩ := exists_mul_ne_d_torus K
  obtain ⟨z, -, hz⟩ := exists_d_eq_mul_join K _ (e.hom.hom.map_mem hx) _ (e.hom.hom.map_mem hy)
    (by rw [← e.hom.hom.map_d, hdx, map_zero]) (by rw [← e.hom.hom.map_d, hdy, map_zero])
  refine h (e.inv.hom.toAlgHom z) ?_
  rw [← e.inv.hom.map_d, hz, ← map_mul]
  exact congrArg (fun f => f.hom.toAlgHom (x * y)) e.hom_inv_id

end ComplementaryLemmas.PolynomialForms
