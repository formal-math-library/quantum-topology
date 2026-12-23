import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Families
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Cones from one lift of the base point

The universal covering of the classifying space contracts to a vertex, so cones for this one lift of
the base point extend to cones for all lifts.

## Main definitions

* `ComplementaryLemmas.InducedTuple.toFamilies`: the family given by simplices and cones on the covering.

## Main results

* `ComplementaryLemmas.InducedTuple.exists_cones`: the extension of the cones.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.InducedTuple

variable {G : Type u} [Group G] {O S : SSet.{u}} {q : O ⟶ S} {z : O _⦋0⦌}
  {c : cover G ⟶ slice (q.app _ z)} {K : SSet.{u}}

/-- A family of simplices with cones for all lifts to the covering. -/
def toFamilies (f : nerve (SingleObj G) ⊗ K ⟶ O) (κ : cover G ⊗ K ⟶ slice z)
    (hκ : κ ≫ body z = proj G ▷ K ≫ f) (hκ' : κ ≫ sliceMap q z = fst _ _ ≫ c) :
    nerve (SingleObj G) ⊗ K ⟶ families q z c where
  app Δ := ↾fun x => ⟨(x.1, f.app Δ x, fun g => κ.app Δ (liftAt x.1 g, x.2)), fun g => by
    let y : (cover G ⊗ K).obj Δ := (liftAt x.1 g, x.2)
    refine ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app hκ Δ) y).trans ?_,
      ConcreteCategory.congr_hom (NatTrans.congr_app hκ' Δ) y⟩
    exact congrArg (fun b => f.app Δ (b, x.2)) (proj_liftAt x.1 g)⟩
  naturality Δ Δ' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Subtype.ext ?_
    refine Prod.ext rfl (Prod.ext ?_ (funext fun g => ?_))
    · exact NatTrans.naturality_apply f θ x
    let y : (cover G ⊗ K).obj Δ :=
      (liftAt x.1 (arr x.1 (θ.unop.toOrderHom (Fin.last _)) * g), x.2)
    refine Eq.trans ?_ (NatTrans.naturality_apply κ θ y)
    exact congrArg (fun b => κ.app Δ' (b, K.map θ x.2)) (liftAt_map x.1 θ g)

variable (G) in
/-- The vertex of the covering given by the neutral element. -/
def one : (cover G) _⦋0⦌ := fun _ => 1

variable (G K) in
/-- The covering contracts to the vertex `one`. -/
def contraction : (cover G ⊗ K) ⊗ Δ[1] ⟶ cover G ⊗ K where
  app _ := ↾fun x => (fun j => if stdSimplex.asOrderHom x.2 j = 0 then x.1.1 j else 1, x.1.2)
  naturality _ _ _ := rfl

/-- Cones for one lift of the base point, and for all lifts on a simplicial subset, extend to cones
for all lifts. -/
theorem exists_cones [InnerFibration q] {P : nerve (SingleObj G) ⟶ S}
    (hP : c ≫ body _ = proj G ≫ P) (L : K.Subcomplex) {f : nerve (SingleObj G) ⊗ K ⟶ O}
    (hf : f ≫ q = fst _ _ ≫ P) {κ₀ : cover G ⊗ (L : SSet.{u}) ⟶ slice z}
    (hκ₀ : κ₀ ≫ body z = cover G ◁ L.ι ≫ proj G ▷ K ≫ f)
    (hκ₀' : κ₀ ≫ sliceMap q z = fst _ _ ≫ c) {κ₁ : K ⟶ slice z}
    (hκ₁ : κ₁ ≫ body z = lift (SSet.const (one G)) (𝟙 K) ≫ proj G ▷ K ≫ f)
    (hκ₁' : κ₁ ≫ sliceMap q z = SSet.const (one G) ≫ c)
    (h : lift (SSet.const (one G)) (𝟙 _) ≫ κ₀ = L.ι ≫ κ₁) :
    ∃ κ : cover G ⊗ K ⟶ slice z, κ ≫ body z = proj G ▷ K ≫ f ∧
      κ ≫ sliceMap q z = fst _ _ ≫ c ∧ cover G ◁ L.ι ≫ κ = κ₀ ∧
      lift (SSet.const (one G)) (𝟙 K) ≫ κ = κ₁ := by
  let A : (cover G ⊗ K).Subcomplex := L.preimage (snd _ _)
  let r : (A : SSet.{u}) ⟶ cover G ⊗ (L : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (L.fromPreimage (snd _ _))
  let A' : (cover G ⊗ K).Subcomplex := Subcomplex.range (lift (SSet.const (one G)) (𝟙 K))
  obtain ⟨a, ha, ha'⟩ := InfinityCat.exists_glue A A' (A ⊔ A') le_rfl (r ≫ κ₀)
    (A'.ι ≫ snd _ _ ≫ κ₁) fun Δ x hA hA' => by
      obtain ⟨y, rfl⟩ := hA'
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) ⟨y, hA⟩
  let π : cover G ⊗ K ⟶ Limits.pullback q (body (q.app _ z)) :=
    Limits.pullback.lift (proj G ▷ K ≫ f) (fst _ _ ≫ c) (by
      rw [Category.assoc, hf, Category.assoc, hP, whiskerRight_fst_assoc])
  have hA : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (cover G ⊗ K).obj Δ) (t : (Δ[1] : SSet.{u}).obj Δ),
      x ∈ (A ⊔ A').obj Δ → (contraction G K).app Δ (x, t) ∈ (A ⊔ A').obj Δ := fun Δ x t hx => by
    obtain hx | ⟨y, rfl⟩ := hx
    · exact Or.inl hx
    · refine Or.inr ⟨y, Prod.ext (funext fun j => ?_) rfl⟩
      exact (ite_self _).symm
  have h₀ : ι₀ ≫ contraction G K = 𝟙 _ := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact Prod.ext (funext fun j => rfl) rfl
  have h₁ : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (cover G ⊗ K).obj Δ),
      (ι₁ ≫ contraction G K).app Δ x ∈ (A ⊔ A').obj Δ := fun Δ x =>
    Or.inr ⟨x.2, Prod.ext (funext fun j => rfl) rfl⟩
  have h₂ : a ≫ toBase q z = (A ⊔ A').ι ≫ π := by
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, toBase, Limits.pullback.lift_fst,
        Limits.pullback.lift_fst]
      refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
      obtain ⟨x, hx | ⟨y, rfl⟩⟩ := x
      · exact (congrArg ((body z).app Δ) (ha Δ x _ hx)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hκ₀ Δ) (r.app Δ ⟨x, hx⟩))
      · exact (congrArg ((body z).app Δ) (ha' Δ _ _ ⟨y, rfl⟩)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hκ₁ Δ) y)
    · rw [Category.assoc, Category.assoc, toBase, Limits.pullback.lift_snd,
        Limits.pullback.lift_snd]
      refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
      obtain ⟨x, hx | ⟨y, rfl⟩⟩ := x
      · exact (congrArg ((sliceMap q z).app Δ) (ha Δ x _ hx)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hκ₀' Δ) (r.app Δ ⟨x, hx⟩))
      · exact (congrArg ((sliceMap q z).app Δ) (ha' Δ _ _ ⟨y, rfl⟩)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hκ₁' Δ) y)
  obtain ⟨κ, hκ, hκ'⟩ := InfinityCat.exists_extension_of_push (contraction G K) hA
    (isRightFibration_toBase q z) h₀ h₁ h₂
  refine ⟨κ, ?_, ?_, ?_, ?_⟩
  · have e := hκ =≫ Limits.pullback.fst _ _
    rwa [Category.assoc, toBase, Limits.pullback.lift_fst, Limits.pullback.lift_fst] at e
  · have e := hκ =≫ Limits.pullback.snd _ _
    rwa [Category.assoc, toBase, Limits.pullback.lift_snd, Limits.pullback.lift_snd] at e
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hκ' Δ)
      ⟨(x.1, x.2.1), Or.inl x.2.2⟩).trans (ha Δ _ _ x.2.2)
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun y => ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hκ' Δ) ⟨_, Or.inr ⟨y, rfl⟩⟩).trans
      (ha' Δ _ _ ⟨y, rfl⟩)

end ComplementaryLemmas.InducedTuple
