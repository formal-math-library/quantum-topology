import Canon.Lemmas.ComplementaryLemmas.InducedTuple.FurtherVertex
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic

/-!
# Families over the classifying space of a group with cones

Let `q : O ⟶ S` be a map of simplicial sets.  A simplex of `O` over a simplex `b` of the classifying
space of `G`, with a cone to a fixed vertex `z` for every lift of `b` to the universal covering, is
a simplex of `families q z c`.  When the cones exhibit the last vertex of a boundary as a relative
product of copies of `z` indexed by `G`, the boundary extends to a simplex.

## Main definitions

* `ComplementaryLemmas.InducedTuple.cover`: the universal covering of the classifying space of a group.
* `ComplementaryLemmas.InducedTuple.families`: the simplices with cones.

## Main results

* `ComplementaryLemmas.InducedTuple.exists_extension_boundary`: the extension from a boundary.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.InducedTuple

open InfinityCat (snoc snoc_castSucc snoc_last)

section Cover

variable (G : Type u) [Group G]

/-- The simplicial set of sequences of elements of `G`. -/
def cover : SSet.{u} where
  obj Δ := Fin (Δ.unop.len + 1) → G
  map θ := ↾fun x => fun j => x (θ.unop.toOrderHom j)

/-- The universal covering of the classifying space. -/
def proj : cover G ⟶ nerve (SingleObj G) where
  app Δ := ↾fun x =>
    { obj := fun _ => SingleObj.star G
      map := fun {j k} _ => (x k * (x j)⁻¹ : G)
      map_id := fun j => mul_inv_cancel (x j)
      map_comp := fun {j k l} _ _ => by
        change x l * (x j)⁻¹ = x l * (x k)⁻¹ * (x k * (x j)⁻¹)
        rw [mul_assoc, inv_mul_cancel_left] }

variable {G}

/-- Simplices of the classifying space with the same arrows are equal. -/
theorem nerve_ext {Δ : SimplexCategoryᵒᵖ} {b b' : (nerve (SingleObj G)).obj Δ}
    (h : ∀ (j k : Fin (Δ.unop.len + 1)) (f : j ⟶ k), (b.map f : G) = b'.map f) : b = b' :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun j k f =>
    (h j k f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The arrow of a simplex from a vertex to the last one, as an element of the group. -/
def arr {Δ : SimplexCategoryᵒᵖ} (b : (nerve (SingleObj G)).obj Δ) (j : Fin (Δ.unop.len + 1)) : G :=
  b.map (homOfLE (Fin.le_last j))

theorem arr_last {Δ : SimplexCategoryᵒᵖ} (b : (nerve (SingleObj G)).obj Δ) :
    arr b (Fin.last _) = 1 :=
  b.map_id _

theorem arr_map {Δ Δ' : SimplexCategoryᵒᵖ} (b : (nerve (SingleObj G)).obj Δ) (θ : Δ ⟶ Δ')
    (j : Fin (Δ'.unop.len + 1)) :
    arr b (θ.unop.toOrderHom (Fin.last _)) * arr ((nerve (SingleObj G)).map θ b) j =
      arr b (θ.unop.toOrderHom j) :=
  (b.map_comp (homOfLE (θ.unop.toOrderHom.monotone (Fin.le_last j)))
    (homOfLE (Fin.le_last _))).symm

/-- The lift of a simplex to the covering with a given last vertex. -/
def liftAt {Δ : SimplexCategoryᵒᵖ} (b : (nerve (SingleObj G)).obj Δ) (g : G) : (cover G).obj Δ :=
  fun j => (arr b j)⁻¹ * g

theorem liftAt_last {Δ : SimplexCategoryᵒᵖ} (b : (nerve (SingleObj G)).obj Δ) (g : G) :
    liftAt b g (Fin.last _) = g := by
  rw [liftAt, arr_last, inv_one, one_mul]

theorem proj_liftAt {Δ : SimplexCategoryᵒᵖ} (b : (nerve (SingleObj G)).obj Δ) (g : G) :
    (proj G).app Δ (liftAt b g) = b :=
  nerve_ext fun j k f => by
    change (arr b k)⁻¹ * g * ((arr b j)⁻¹ * g)⁻¹ = b.map f
    have h : arr b k * b.map f = arr b j := (b.map_comp f (homOfLE (Fin.le_last k))).symm
    rw [← h]
    group

theorem liftAt_map {Δ Δ' : SimplexCategoryᵒᵖ} (b : (nerve (SingleObj G)).obj Δ) (θ : Δ ⟶ Δ')
    (g : G) : liftAt ((nerve (SingleObj G)).map θ b) g =
      (cover G).map θ (liftAt b (arr b (θ.unop.toOrderHom (Fin.last _)) * g)) :=
  funext fun j => by
    change (arr _ j)⁻¹ * g = (arr b (θ.unop.toOrderHom j))⁻¹ * (_ * g)
    rw [← arr_map b θ j]
    group

theorem arr_mul_liftAt {Δ Δ' : SimplexCategoryᵒᵖ} (b : (nerve (SingleObj G)).obj Δ) (θ : Δ ⟶ Δ')
    (j : Fin (Δ'.unop.len + 1)) (g : G) :
    arr ((nerve (SingleObj G)).map θ b) j * liftAt b g (θ.unop.toOrderHom j) =
      liftAt b g (θ.unop.toOrderHom (Fin.last _)) := by
  rw [liftAt, liftAt, ← arr_map b θ j]
  group

end Cover

section Families

variable {G : Type u} [Group G] {O S : SSet.{u}} (q : O ⟶ S) (z : O _⦋0⦌)
  (c : cover G ⟶ slice (q.app _ z))

/-- The simplices of `O` over the simplices of the classifying space, with a cone to `z` for every
lift of the simplex to the covering. -/
def families : SSet.{u} where
  obj Δ := {w : (nerve (SingleObj G)).obj Δ × O.obj Δ × (G → (slice z).obj Δ) //
    ∀ g, (body z).app Δ (w.2.2 g) = w.2.1 ∧
      (sliceMap q z).app Δ (w.2.2 g) = c.app Δ (liftAt w.1 g)}
  map {Δ Δ'} θ := ↾fun w => ⟨((nerve (SingleObj G)).map θ w.1.1, O.map θ w.1.2.1, fun g =>
      (slice z).map θ (w.1.2.2 (arr w.1.1 (θ.unop.toOrderHom (Fin.last _)) * g))), fun g => by
    refine ⟨?_, ?_⟩
    · exact (NatTrans.naturality_apply (body z) θ _).trans (congrArg (O.map θ) (w.2 _).1)
    · refine (NatTrans.naturality_apply (sliceMap q z) θ _).trans ?_
      refine (congrArg ((slice _).map θ) (w.2 _).2).trans ?_
      exact (NatTrans.naturality_apply c θ _).symm.trans
        (congrArg (c.app Δ') (liftAt_map w.1.1 θ g).symm)⟩
  map_id Δ := ConcreteCategory.hom_ext _ _ fun w => Subtype.ext
    (Prod.ext (Functor.map_id_apply _ _ _) (Prod.ext (Functor.map_id_apply _ _ _)
      (funext fun g => by
        change (slice z).map (𝟙 Δ) (w.1.2.2 (arr w.1.1 (Fin.last _) * g)) = w.1.2.2 g
        rw [Functor.map_id_apply, arr_last, one_mul])))
  map_comp {Δ Δ' Δ''} θ ψ := ConcreteCategory.hom_ext _ _ fun w => Subtype.ext
    (Prod.ext (Functor.map_comp_apply _ _ _ _) (Prod.ext (Functor.map_comp_apply _ _ _ _)
      (funext fun g => by
        change (slice z).map (θ ≫ ψ) (w.1.2.2 (arr w.1.1 _ * g)) =
          (slice z).map ψ ((slice z).map θ (w.1.2.2 (arr w.1.1 _ *
            (arr ((nerve (SingleObj G)).map θ w.1.1) _ * g))))
        rw [Functor.map_comp_apply, ← mul_assoc, arr_map]
        rfl)))

/-- The simplex of the classifying space. -/
def base : families q z c ⟶ nerve (SingleObj G) where
  app Δ := ↾fun w => w.1.1

/-- The simplex of `O`. -/
def total : families q z c ⟶ O where
  app Δ := ↾fun w => w.1.2.1

variable {q z c}

/-- The values of a map out of a simplicial subset of a simplex that is given by a simplex. -/
theorem app_eq_map {X : SSet.{u}} {m : ℕ} {L : (Δ[m] : SSet.{u}).Subcomplex}
    {f : (L : SSet.{u}) ⟶ X} {x : X _⦋m⦌} (hf : f = L.ι ≫ SSet.yonedaEquiv.symm x)
    {Δ : SimplexCategoryᵒᵖ} (s : (L : SSet.{u}).obj Δ) :
    f.app Δ s = X.map (stdSimplex.objEquiv s.1).op x := by
  subst hf
  exact yonedaEquiv_symm_app_objEquiv_symm x (stdSimplex.objEquiv s.1)

/-- The cones of a family on a simplicial subset of a simplex, for one lift of the simplex. -/
def coneAt {m : ℕ} {L : (Δ[m] : SSet.{u}).Subcomplex} (a : (L : SSet.{u}) ⟶ families q z c)
    {b : (nerve (SingleObj G)) _⦋m⦌}
    (hb : a ≫ base q z c = L.ι ≫ SSet.yonedaEquiv.symm b) (g : G) : (L : SSet.{u}) ⟶ slice z where
  app Δ := ↾fun s =>
    (a.app Δ s).1.2.2 (liftAt b g ((stdSimplex.objEquiv s.1).toOrderHom (Fin.last _)))
  naturality Δ Δ' θ := ConcreteCategory.hom_ext _ _ fun s => by
    have h : (a.app Δ s).1.1 = (nerve (SingleObj G)).map (stdSimplex.objEquiv s.1).op b :=
      app_eq_map hb s
    refine (congrArg (fun w : (families q z c).obj Δ' => w.1.2.2 _)
      (NatTrans.naturality_apply a θ s)).trans ?_
    refine congrArg (fun g => (slice z).map θ ((a.app Δ s).1.2.2 g)) ?_
    rw [h]
    exact arr_mul_liftAt b (stdSimplex.objEquiv s.1).op _ g

theorem liftAt_liftAt {Δ Δ' : SimplexCategoryᵒᵖ} (b : (nerve (SingleObj G)).obj Δ) (θ : Δ ⟶ Δ')
    (g : G) : liftAt ((nerve (SingleObj G)).map θ b)
      (liftAt b g (θ.unop.toOrderHom (Fin.last _))) = (cover G).map θ (liftAt b g) :=
  funext fun j => by
    change (arr _ j)⁻¹ * _ = liftAt b g (θ.unop.toOrderHom j)
    rw [← arr_mul_liftAt b θ j g, inv_mul_cancel_left]

theorem coneAt_body {m : ℕ} {L : (Δ[m] : SSet.{u}).Subcomplex}
    (a : (L : SSet.{u}) ⟶ families q z c) {b : (nerve (SingleObj G)) _⦋m⦌}
    (hb : a ≫ base q z c = L.ι ≫ SSet.yonedaEquiv.symm b) (g : G) :
    coneAt a hb g ≫ body z = a ≫ total q z c := by
  ext Δ s
  exact ((a.app Δ s).2 _).1

theorem coneAt_sliceMap {m : ℕ} {L : (Δ[m] : SSet.{u}).Subcomplex}
    (a : (L : SSet.{u}) ⟶ families q z c) {b : (nerve (SingleObj G)) _⦋m⦌}
    (hb : a ≫ base q z c = L.ι ≫ SSet.yonedaEquiv.symm b) (g : G) :
    coneAt a hb g ≫ sliceMap q z = L.ι ≫ SSet.yonedaEquiv.symm (c.app _ (liftAt b g)) := by
  ext Δ s
  have h : (a.app Δ s).1.1 = (nerve (SingleObj G)).map (stdSimplex.objEquiv s.1).op b :=
    app_eq_map hb s
  refine ((a.app Δ s).2 _).2.trans ?_
  rw [h]
  refine (congrArg (c.app Δ) (liftAt_liftAt b (stdSimplex.objEquiv s.1).op g)).trans ?_
  refine (NatTrans.naturality_apply c _ _).trans ?_
  exact (app_eq_map (f := L.ι ≫ SSet.yonedaEquiv.symm (c.app _ (liftAt b g))) rfl s).symm

variable {P : nerve (SingleObj G) ⟶ S} (hP : c ≫ body _ = proj G ≫ P)

include hP

theorem total_comp : total q z c ≫ q = base q z c ≫ P := by
  ext Δ w
  change q.app Δ w.1.2.1 = P.app Δ w.1.1
  rw [← (w.2 1).1]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (sliceMap_body q z) Δ)
    (w.1.2.2 1)).symm.trans ?_
  refine (congrArg ((body _).app Δ) (w.2 1).2).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hP Δ) (liftAt w.1.1 1)).trans ?_
  exact congrArg (P.app Δ) (proj_liftAt w.1.1 1)

/-- A family on the boundary of a simplex over a simplex of the classifying space extends to the
simplex if the cones at the last vertex make it a relative product. -/
theorem exists_extension_boundary {n : ℕ} (ε : Fin n ≃ G) {k : ℕ}
    (a : (∂Δ[k + 1] : SSet.{u}) ⟶ families q z c) {b : (nerve (SingleObj G)) _⦋k + 1⦌}
    (hb : a ≫ base q z c = ∂Δ[k + 1].ι ≫ SSet.yonedaEquiv.symm b)
    (hlim : IsDiscreteRelativeLimit q
      (a.app _ (InfinityCat.boundaryVertex k (Fin.last (k + 1)))).1.2.1 fun j =>
        ((a.app _ (InfinityCat.boundaryVertex k (Fin.last (k + 1)))).1.2.2 (ε j)).1) :
    ∃ τ : Δ[k + 1] ⟶ families q z c, ∂Δ[k + 1].ι ≫ τ = a ∧
      τ ≫ base q z c = SSet.yonedaEquiv.symm b := by
  have hcone : ∀ g, ∃ σ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ O,
      ∀ (Δ : SimplexCategoryᵒᵖ) (s : (∂Δ[k + 1] : SSet.{u}).obj Δ)
        (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}).obj (op ⦋Δ.unop.len + 1⦌)),
        t.1 = cone s.1 → σ.app _ t = ((coneAt a hb g).app _ s).1 := fun g =>
    exists_horn_of_boundary (coneAt a hb g)
  choose σ hσ using hcone
  have hP' : ∀ g, (body _).app _ (c.app _ (liftAt b g)) = P.app _ b := fun g =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hP _) (liftAt b g)).trans
      (congrArg (P.app _) (proj_liftAt b g))
  have h₁ : ∀ v : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌,
      v.1 = stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)) → (a ≫ total q z c).app _ v =
        (a.app _ (InfinityCat.boundaryVertex k (Fin.last (k + 1)))).1.2.1 := fun v hv => by
    obtain rfl : v = InfinityCat.boundaryVertex k (Fin.last (k + 1)) := Subtype.ext hv
    rfl
  have h₂ : ∀ j, (σ (ε j)).app _ (horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc
      (Fin.last (k + 2)) (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega))) =
      ((a.app _ (InfinityCat.boundaryVertex k (Fin.last (k + 1)))).1.2.2 (ε j)).1 := fun j => by
    refine (hσ (ε j) _ (InfinityCat.boundaryVertex k (Fin.last (k + 1))) _ ?_).trans ?_
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      fin_cases l
      exacts [(snoc_castSucc (stdSimplex.objEquiv (InfinityCat.boundaryVertex.{u} k
        (Fin.last (k + 1))).1) 0).symm, (snoc_last (stdSimplex.objEquiv
        (InfinityCat.boundaryVertex.{u} k (Fin.last (k + 1))).1)).symm]
    · exact congrArg (fun g => ((a.app _ _).1.2.2 g).1) (liftAt_last b (ε j))
  have h₃ : ∀ j m (s : (∂Δ[k + 1] : SSet.{u}).obj m)
      (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}).obj m),
      t.1 = (stdSimplex.δ (Fin.last (k + 2))).app m s.1 →
        (σ (ε j)).app m t = (a ≫ total q z c).app m s := fun j m s t ht => by
    rw [app_init (hσ (ε j)) s t ht, coneAt_body]
  have h₄ : ∂Δ[k + 1].ι ≫ SSet.yonedaEquiv.symm (P.app _ b) = (a ≫ total q z c) ≫ q := by
    rw [Category.assoc, total_comp hP, ← Category.assoc, hb, Category.assoc, yonedaEquiv_symm_comp]
  have h₅ : ∀ j, Λ[k + 2, Fin.last (k + 2)].ι ≫
      SSet.yonedaEquiv.symm (c.app _ (liftAt b (ε j))).1 = σ (ε j) ≫ q := fun j => by
    refine horn_hom_ext fun s => ?_
    refine Eq.trans ?_ (congrArg (q.app _) (hσ (ε j) _ s _ rfl)).symm
    refine Eq.trans ?_ (congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app (coneAt_sliceMap a hb (ε j)) _) s)).symm
    refine (app_eq_map (f := Λ[k + 2, Fin.last (k + 2)].ι ≫ SSet.yonedaEquiv.symm _) rfl
      ⟨cone s.1, cone_mem_horn s⟩).trans ?_
    exact (congrArg Subtype.val (app_eq_map (f := ∂Δ[k + 1].ι ≫ SSet.yonedaEquiv.symm
      (c.app _ (liftAt b (ε j)))) rfl s)).symm
  have h₆ : ∀ j, stdSimplex.δ (Fin.last (k + 2)) ≫
      SSet.yonedaEquiv.symm (c.app _ (liftAt b (ε j))).1 = SSet.yonedaEquiv.symm (P.app _ b) :=
    fun j => by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← hP' (ε j)]
    exact congrArg (fun θ : ⦋k + 1⦌ ⟶ ⦋k + 2⦌ => SSet.yonedaEquiv.symm (S.map θ.op _))
      (init_mk (k + 1)).symm
  obtain ⟨ω, hω, hωq, hω'⟩ := hlim k (a ≫ total q z c) (fun j => σ (ε j))
    (SSet.yonedaEquiv.symm (P.app _ b))
    (fun j => SSet.yonedaEquiv.symm (c.app _ (liftAt b (ε j))).1) h₁ h₂ h₃ h₄ h₅ h₆
  choose σ' hσ' hσ'q hσ'ω using hω'
  have key : ∀ (j : Fin n) (Δ : SimplexCategoryᵒᵖ) (s : (∂Δ[k + 1] : SSet.{u}).obj Δ),
      O.map (snoc (stdSimplex.objEquiv s.1)).op (SSet.yonedaEquiv (σ' j)) =
        ((coneAt a hb (ε j)).app _ s).1 := fun j Δ s => by
    rw [← hσ (ε j) _ s ⟨cone s.1, cone_mem_horn s⟩ rfl]
    refine (app_eq_map (f := σ (ε j)) (x := SSet.yonedaEquiv (σ' j)) ?_ _).symm
    rw [Equiv.symm_apply_apply, hσ' j]
  let W : (families q z c) _⦋k + 1⦌ := ⟨(b, SSet.yonedaEquiv ω, fun g =>
    ⟨SSet.yonedaEquiv (σ' (ε.symm g)), by
      refine Eq.trans ?_ ((coneAt a hb (ε (ε.symm g))).app _ (InfinityCat.boundaryVertex k 0)).2
      rw [← key, ← Functor.map_comp_apply, ← op_comp, atLast_comp_snoc]⟩), fun g => by
    refine ⟨?_, Subtype.ext ?_⟩
    · refine (congrArg (fun θ : ⦋k + 1⦌ ⟶ ⦋k + 2⦌ => O.map θ.op
        (SSet.yonedaEquiv (σ' (ε.symm g)))) (init_mk (k + 1))).trans ?_
      rw [← hσ'ω (ε.symm g), stdSimplex.yonedaEquiv_δ_comp]
      rfl
    · refine (yonedaEquiv_comp (σ' (ε.symm g)) q).symm.trans ?_
      rw [hσ'q, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
  refine ⟨SSet.yonedaEquiv.symm W, ?_, ?_⟩
  · ext Δ s
    refine (app_eq_map (f := ∂Δ[k + 1].ι ≫ SSet.yonedaEquiv.symm W) rfl s).trans
      (Subtype.ext (Prod.ext (app_eq_map hb s).symm (Prod.ext ?_ (funext fun g =>
        Subtype.ext ?_))))
    · refine (app_eq_map (f := a ≫ total q z c) (x := SSet.yonedaEquiv ω) ?_ s).symm
      rw [Equiv.symm_apply_apply, hω]
    · refine (key (ε.symm (arr b _ * g)) Δ s).trans ?_
      refine congrArg (fun g => ((a.app Δ s).1.2.2 g).1) ?_
      rw [Equiv.apply_symm_apply]
      exact inv_mul_cancel_left (arr b _) g
  · rw [yonedaEquiv_symm_comp]
    rfl

end Families

end ComplementaryLemmas.InducedTuple
