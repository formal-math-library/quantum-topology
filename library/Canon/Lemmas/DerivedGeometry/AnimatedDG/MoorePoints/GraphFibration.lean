import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.TrivialFibration
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianCones

/-!
# Moore equivalences of simplicial abelian groups are weak equivalences

The simplices of `B` one dimension higher with vertex `0` at zero form a simplicial abelian group
without homotopy, whose faces `0` reach every simplex with vertices in the component of zero. So a
Moore equivalence `A ⟶ B` is the inclusion of `A` into its sum with this group, followed by a
surjective Moore equivalence to `B`.

## Main definitions and results

* `DerivedGeometry.graphSum f`, `DerivedGeometry.graphProjection f`
* `DerivedGeometry.IsMooreEquivalence.isWeakEquivalence_underlyingSetMap`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace DerivedGeometry

variable {A B : SimplicialObject AddCommGrpCat.{u}}

/-- The cones on the simplices of `B` with cone point zero, dimension by dimension. -/
noncomputable def zeroCones (B : SimplicialObject AddCommGrpCat.{u}) (d : SimplexCategoryᵒᵖ) :
    AddSubgroup (B.obj (op ⦋d.unop.len + 1⦌)) :=
  (B.map (apexHom d.unop.len).op).hom.ker

theorem map_mem_zeroCones {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    {y : B.obj (op ⦋d.unop.len + 1⦌)} (hy : y ∈ zeroCones B d) :
    B.map (consHom θ.unop).op y ∈ zeroCones B e :=
  AddMonoidHom.mem_ker.2 ((Functor.map_comp_apply B _ _ y).symm.trans
    ((congrArg (fun g => B.map (Quiver.Hom.op g) y) (apexHom_consHom θ.unop)).trans hy))

variable (A B) in
/-- The sum of `A` and the cones of `B` with cone point zero. -/
noncomputable def graphSum : SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of (A.obj d × zeroCones B d)
  map θ := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun z => (A.map θ z.1, ⟨B.map (consHom θ.unop).op z.2.1, map_mem_zeroCones θ z.2.2⟩))
    fun z z' => Prod.ext (map_add (A.map θ).hom _ _)
      (Subtype.ext (map_add (B.map (consHom θ.unop).op).hom _ _)))
  map_id d := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z =>
    Prod.ext (Functor.map_id_apply A d z.1) (Subtype.ext (by
      change B.map (consHom (𝟙 d.unop)).op z.2.1 = z.2.1
      rw [consHom_id, op_id, Functor.map_id_apply])))
  map_comp θ θ' := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z =>
    Prod.ext (Functor.map_comp_apply A θ θ' z.1) (Subtype.ext (by
      change B.map (consHom (θ'.unop ≫ θ.unop)).op z.2.1 = _
      rw [consHom_comp, op_comp, Functor.map_comp_apply]
      rfl)))

/-- A simplex of the sum. -/
abbrev GraphSimplex (A B : SimplicialObject AddCommGrpCat.{u}) (d : SimplexCategoryᵒᵖ) : Type u :=
  A.obj d × zeroCones B d

/-- The map from the sum given by `f` and the faces opposite the cone points. -/
noncomputable def graphProjection (f : A ⟶ B) : graphSum A B ⟶ B where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun z => f.app d z.1 + B.map (SimplexCategory.δ (n := d.unop.len) 0).op z.2.1)
    fun z z' => by
      refine (congrArg₂ (· + ·) (map_add (f.app d).hom _ _)
        (map_add (B.map (SimplexCategory.δ (n := d.unop.len) 0).op).hom _ _)).trans ?_
      exact add_add_add_comm _ _ _ _)
  naturality d e θ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => by
    change f.app e (A.map θ z.1) + B.map (SimplexCategory.δ (n := e.unop.len) 0).op
        (B.map (consHom θ.unop).op z.2.1) =
      B.map θ (f.app d z.1 + B.map (SimplexCategory.δ (n := d.unop.len) 0).op z.2.1)
    rw [map_add, NatTrans.naturality_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← op_comp, δ_zero_comp_consHom]
    rfl)

theorem graphSum_δ_fst {n : ℕ} (j : Fin (n + 2)) (z : GraphSimplex A B (op ⦋n + 1⦌)) :
    ((graphSum A B).δ j z).1 = A.δ j z.1 :=
  rfl

theorem graphSum_δ_snd {n : ℕ} (j : Fin (n + 2)) (z : GraphSimplex A B (op ⦋n + 1⦌)) :
    ((graphSum A B).δ j z).2.1 = B.δ j.succ (z.2.1 : B _⦋n + 2⦌) :=
  congrArg (fun g => B.map (Quiver.Hom.op g) z.2.1) (consHom_δ j)

/-- The cone with cone point zero on a cone with cone point zero. -/
noncomputable def zeroDoubleCone {n : ℕ} (c : zeroCones B (op ⦋n⦌)) : zeroCones B (op ⦋n + 1⦌) :=
  ⟨B.σ 0 (c.1 : B _⦋n + 1⦌), AddMonoidHom.mem_ker.2 ((Functor.map_comp_apply B _ _ c.1).symm.trans
    ((congrArg (fun g => B.map (Quiver.Hom.op g) c.1)
      (show apexHom (n + 1) ≫ SimplexCategory.σ 0 = apexHom n from
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))).trans c.2))⟩

theorem hasNoFaces_fst {n : ℕ} {z : GraphSimplex A B (op ⦋n⦌)}
    (hz : HasNoFaces (A := graphSum A B) z) : HasNoFaces z.1 := by
  cases n with
  | zero => trivial
  | succ m => exact fun l => congrArg Prod.fst (hz l)

/-- Where the cone part has no faces, it gives that the face opposite the cone point is null. -/
theorem isMooreNull_tail {n : ℕ} {z : GraphSimplex A B (op ⦋n⦌)}
    (hz : HasNoFaces (A := graphSum A B) z) : IsMooreNull (B.δ 0 (z.2.1 : B _⦋n + 1⦌)) := by
  refine ⟨z.2.1, rfl, fun j hj => ?_⟩
  cases n with
  | zero =>
    obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
    exact (congrArg (fun g => B.map (Quiver.Hom.op g) z.2.1)
      (SimplexCategory.Hom.ext_zero_left (SimplexCategory.δ 1) (apexHom 0) rfl)).trans z.2.2
  | succ m =>
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
    exact (graphSum_δ_snd l z).symm.trans (congrArg (fun x => (Prod.snd x).1) (hz l))

/-- The cone part of a simplex without faces is the face `0` of a double cone. -/
theorem exists_zeroDoubleCone {n : ℕ} {z : GraphSimplex A B (op ⦋n⦌)}
    (hz : HasNoFaces (A := graphSum A B) z) (u : A _⦋n + 1⦌) (hu₀ : A.δ 0 u = z.1)
    (hu : ∀ j, j ≠ 0 → A.δ j u = 0) : IsMooreNull (A := graphSum A B) z := by
  refine ⟨((u, zeroDoubleCone z.2) : GraphSimplex A B (op ⦋n + 1⦌)),
    Prod.ext ((graphSum_δ_fst _ _).trans hu₀) (Subtype.ext ?_), fun j hj =>
      Prod.ext ((graphSum_δ_fst _ _).trans (hu j hj)) (Subtype.ext ?_)⟩
  · refine (graphSum_δ_snd 0 ((u, zeroDoubleCone z.2) : GraphSimplex A B (op ⦋n + 1⦌))).trans ?_
    exact δ_σ_succ 0 _
  · refine (graphSum_δ_snd j ((u, zeroDoubleCone z.2) : GraphSimplex A B (op ⦋n + 1⦌))).trans ?_
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
    refine (ConcreteCategory.congr_hom (B.δ_comp_σ_of_gt (i := l.succ) (j := (0 : Fin (n + 1)))
      (Fin.succ_pos l)) _).trans ?_
    have h : B.δ l.succ (z.2.1 : B _⦋n + 1⦌) = 0 := by
      cases n with
      | zero =>
        obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (congrArg (fun g => B.map (Quiver.Hom.op g) z.2.1)
          (SimplexCategory.Hom.ext_zero_left (SimplexCategory.δ 1) (apexHom 0) rfl)).trans z.2.2
      | succ m => exact (graphSum_δ_snd l z).symm.trans (congrArg (fun x => (Prod.snd x).1) (hz l))
    exact (congrArg (B.σ 0) h).trans (map_zero _)

/-- The projection of a Moore equivalence is one. -/
theorem isMooreEquivalence_graphProjection {f : A ⟶ B} (hf : IsMooreEquivalence f) :
    IsMooreEquivalence (graphProjection f) where
  injective n z hz h := by
    have hz₁ : f.app _ z.1 = (graphProjection f).app _ z + (-B.δ 0 (z.2.1 : B _⦋n + 1⦌)) :=
      (add_neg_cancel_right _ _).symm
    obtain ⟨u, hu₀, hu⟩ := hf.injective z.1 (hasNoFaces_fst hz) (hz₁.symm ▸ h.add (by
      obtain ⟨y, hy₀, hy⟩ := isMooreNull_tail hz
      exact ⟨-y, by rw [map_neg, hy₀], fun j hj => by rw [map_neg, hy j hj, neg_zero]⟩))
    exact exists_zeroDoubleCone hz u hu₀ hu
  surjective n b hb := by
    obtain ⟨a, ha, h⟩ := hf.surjective b hb
    refine ⟨((a, 0) : GraphSimplex A B (op ⦋n⦌)), ?_, ?_⟩
    · cases n with
      | zero => trivial
      | succ m =>
        exact fun l => Prod.ext ((graphSum_δ_fst _ _).trans (ha l))
          (Subtype.ext ((graphSum_δ_snd l ((a, 0) : GraphSimplex A B (op ⦋m + 1⦌))).trans
            (map_zero _)))
    · have e : (graphProjection f).app _ ((a, 0) : GraphSimplex A B (op ⦋n⦌)) = f.app _ a :=
        (congrArg (f.app _ a + ·) (map_zero _)).trans (add_zero _)
      exact e.symm ▸ h

/-- The projection of a Moore equivalence is surjective in every dimension. -/
theorem surjective_graphProjection {f : A ⟶ B} (hf : IsMooreEquivalence f)
    (d : SimplexCategoryᵒᵖ) : Function.Surjective ((graphProjection f).app d) := by
  intro b
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ n =>
  obtain ⟨a₀, -, e, he₀, he⟩ :=
    hf.surjective (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b : B _⦋0⦌) trivial
  let a : A _⦋n⦌ := A.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op a₀
  let ρ : ⦋n + 1⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 fun _ => 1
      monotone' := fun i j h => by
        induction i using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ i =>
          induction j using Fin.cases with
          | zero => exact absurd h (Fin.succ_pos i).not_ge
          | succ j => exact le_refl _ }
  let b' : B _⦋n⦌ :=
    b - B.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b)
  let c : B _⦋n + 1⦌ := B.σ 0 b' + B.map ρ.op e
  have hb' : B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b' = 0 := by
    rw [map_sub, ← Functor.map_comp_apply B _ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op,
      ← op_comp, show SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 = 𝟙 _ from
        SimplexCategory.isTerminalZero.hom_ext _ _, op_id, Functor.map_id_apply, sub_self]
  have hc : c ∈ zeroCones B (op ⦋n⦌) := by
    refine AddMonoidHom.mem_ker.2 ?_
    change B.map (apexHom n).op (B.σ 0 b' + B.map ρ.op e) = 0
    have h₁ : B.map (apexHom n).op (B.σ 0 b') = 0 :=
      (Functor.map_comp_apply B _ _ b').symm.trans
        ((congrArg (fun g => B.map (Quiver.Hom.op g) b')
          (SimplexCategory.Hom.ext_zero_left (apexHom n ≫ SimplexCategory.σ 0)
            (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) rfl)).trans hb')
    have h₂ : B.map (apexHom n).op (B.map ρ.op e) = 0 :=
      (Functor.map_comp_apply B _ _ e).symm.trans
        ((congrArg (fun g => B.map (Quiver.Hom.op g) e)
          (SimplexCategory.Hom.ext_zero_left (apexHom n ≫ ρ) (SimplexCategory.δ 1) rfl)).trans
            (he 1 (by decide)))
    rw [map_add, h₁, h₂, add_zero]
  refine ⟨((a, ⟨c, hc⟩) : GraphSimplex A B (op ⦋n⦌)), ?_⟩
  change f.app _ a + B.δ 0 (B.σ 0 b' + B.map ρ.op e) = b
  have h₃ : B.δ 0 (B.map ρ.op e) = B.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (B.δ 0 e) :=
    (Functor.map_comp_apply B _ _ e).symm.trans
      ((congrArg (fun g => B.map (Quiver.Hom.op g) e)
        (show SimplexCategory.δ 0 ≫ ρ =
            SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 0 from
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))).trans
        (Functor.map_comp_apply B _ _ e))
  have h₄ : B.δ 0 (B.σ 0 b') = b' := δ_σ_castSucc (0 : Fin (n + 1)) b'
  rw [map_add, h₄, h₃, he₀, map_sub, NatTrans.naturality_apply, add_left_comm, add_sub_cancel]
  exact sub_add_cancel b _

/-- The inclusion of the first summand. -/
noncomputable def graphIncl (A B : SimplicialObject AddCommGrpCat.{u}) : A ⟶ graphSum A B where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.inl (A.obj d) (zeroCones B d))
  naturality _ _ θ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ =>
    Prod.ext rfl (Subtype.ext (map_zero (B.map (consHom θ.unop).op).hom).symm))

/-- The projection to the first summand. -/
noncomputable def graphFst (A B : SimplicialObject AddCommGrpCat.{u}) : graphSum A B ⟶ A where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.fst (A.obj d) (zeroCones B d))
  naturality _ _ _ := rfl

theorem isMooreEquivalence_graphFst (A B : SimplicialObject AddCommGrpCat.{u}) :
    IsMooreEquivalence (graphFst A B) where
  injective _ _ hz := fun ⟨u, hu₀, hu⟩ => exists_zeroDoubleCone hz u hu₀ hu
  surjective n a ha := by
    refine ⟨((a, 0) : GraphSimplex A B (op ⦋n⦌)), ?_, ?_⟩
    · cases n with
      | zero => trivial
      | succ m =>
        exact fun l => Prod.ext ((graphSum_δ_fst _ _).trans (ha l))
          (Subtype.ext ((graphSum_δ_snd l ((a, 0) : GraphSimplex A B (op ⦋m + 1⦌))).trans
            (map_zero _)))
    · have e : a - (graphFst A B).app _ ((a, 0) : GraphSimplex A B (op ⦋n⦌)) = 0 := sub_self a
      exact e.symm ▸ IsMooreNull.zero

/-- A Moore equivalence is a weak homotopy equivalence. -/
theorem IsMooreEquivalence.isWeakEquivalence_underlyingSetMap {f : A ⟶ B}
    (hf : IsMooreEquivalence f) : HigherCat.IsWeakEquivalence (underlyingSetMap f) := by
  have h₁ : underlyingSetMap (graphIncl A B) ≫ underlyingSetMap (graphFst A B) = 𝟙 _ := rfl
  have h₂ : underlyingSetMap f =
      underlyingSetMap (graphIncl A B) ≫ underlyingSetMap (graphProjection f) := by
    ext d a
    exact ((congrArg (f.app d a + ·) (map_zero _)).trans (add_zero _)).symm
  have hfst := (isMooreEquivalence_graphFst A B).isWeakEquivalence_of_surjective fun d a =>
    ⟨((a, 0) : GraphSimplex A B d), rfl⟩
  rw [h₂]
  exact (hfst.of_comp_right (h₁.symm ▸ HigherCat.isWeakEquivalence_id _)).comp
    ((isMooreEquivalence_graphProjection hf).isWeakEquivalence_of_surjective
      (surjective_graphProjection hf))

end DerivedGeometry
