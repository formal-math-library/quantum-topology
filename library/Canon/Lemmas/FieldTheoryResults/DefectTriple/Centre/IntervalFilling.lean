/-
Families on arrows from families on squares.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.CellArrows
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.IntervalArrows
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Families on all arrows

A family on the squares of arrows gives families on the separated chains of intervals of each
simplex of arrows.  As the given chains include into all chains by an inner anodyne extension,
these extend simplex by simplex, and the trivial intervals give a family on all arrows that
agrees with the given ones on the given parameters and on the arrows out of each object.

## Main results

* `FieldTheoryResults.DefectTriple.Squares.exists_family_on_arrows`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.Squares

open FieldTheoryResults.DefectTriple.Interval (mapNerve arrows separated)

variable {C D P X S : SSet.{u}} {F : C ⟶ D} {m n : ℕ} (u : P ⊗ D ⟶ S) (q : X ⟶ S)
  (P' : P.Subcomplex) (G₀ : (P' : SSet.{u}) ⊗ arrowsFrom F ⟶ X)
  (G : ∀ σ : (Δ[0] : SSet.{u}) ⟶ C, P ⊗ cells F σ ⟶ X) (Φ : P ⊗ squares F ⟶ X)

/-- Families on the intervals of a simplex of arrows: over the targets, the given ones on the
given parameters, on the separated chains and on the arrows out of one object. -/
def IsFilling (z : (Δ[n] : SSet.{u}) ⟶ arrowsFrom F) (K : P ⊗ nerve (Interval.{u} n) ⟶ X) :
    Prop :=
  K ≫ q = P ◁ (arrows z ≫ arrowsFrom.π F) ≫ u ∧
    P'.ι ▷ _ ≫ K = (P' : SSet.{u}) ◁ arrows z ≫ G₀ ∧
    P ◁ (separated n).ι ≫ K = P ◁ Interval.squares z ≫ Φ ∧
    ∀ (m : ℕ) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (σ : (Δ[0] : SSet.{u}) ⟶ C)
      (c : nerve (Interval.{u} m) ⟶ cells F σ),
      c ≫ cellArrows F σ = mapNerve θ ≫ arrows z → P ◁ mapNerve θ ≫ K = P ◁ c ≫ G σ

variable {u q P' G₀ G Φ}

/-- Monotone maps of the ends keep separated chains. -/
def separatedMap (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    (separated.{u} m : SSet.{u}) ⟶ (separated n : SSet.{u}) :=
  Subcomplex.lift ((separated m).ι ≫ mapNerve θ) (by
    rintro d _ ⟨x, rfl⟩
    intro a ha b hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact θ.toOrderHom.monotone (x.2 _ ⟨i, rfl⟩ _ ⟨j, rfl⟩))

theorem separatedMap_squares (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (z : (Δ[n] : SSet.{u}) ⟶ arrowsFrom F) :
    separatedMap θ ≫ Interval.squares z = Interval.squares (SSet.stdSimplex.map θ ≫ z) :=
  Interval.map_squares θ z _ (Subcomplex.lift_ι _ _)

/-- Families on intervals restrict along maps of the simplices. -/
theorem IsFilling.map {z : (Δ[n] : SSet.{u}) ⟶ arrowsFrom F}
    {K : P ⊗ nerve (Interval.{u} n) ⟶ X} (h : IsFilling u q P' G₀ G Φ z K)
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    IsFilling u q P' G₀ G Φ (SSet.stdSimplex.map θ ≫ z) (P ◁ mapNerve θ ≫ K) := by
  refine ⟨?_, ?_, ?_, fun l η σ c hc => ?_⟩
  · rw [Category.assoc, h.1, ← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc,
      Interval.map_arrows]
  · rw [← whisker_exchange_assoc, h.2.1, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Interval.map_arrows]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← separatedMap_squares,
      MonoidalCategory.whiskerLeft_comp_assoc _ (separatedMap θ), ← h.2.2.1,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rfl
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, Interval.mapNerve_comp]
    refine h.2.2.2 l _ σ c (hc.trans ?_)
    rw [← Interval.map_arrows, ← Category.assoc, Interval.mapNerve_comp]

/-- A chain of intervals with ends in the range of an injective map comes from the map. -/
theorem exists_mapNerve_eq (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (hθ : Function.Injective θ.toOrderHom) {d : SimplexCategoryᵒᵖ}
    (x : (nerve (Interval.{u} n)).obj d)
    (hx : ∀ i, (x.obj i).left ∈ Set.range θ.toOrderHom ∧ (x.obj i).right ∈ Set.range θ.toOrderHom) :
    ∃ y : (nerve (Interval.{u} m)).obj d, (mapNerve θ).app d y = x := by
  have hs : StrictMono θ.toOrderHom := θ.toOrderHom.monotone.strictMono_of_injective hθ
  choose l hl using fun i => (hx i).1
  choose r hr using fun i => (hx i).2
  refine ⟨Monotone.functor (f := fun i => (⟨l i, r i, hs.le_iff_le.1 (by
    rw [hl, hr]; exact (x.obj i).left_le_right)⟩ : Interval.{u} m)) fun i j h => ?_, ?_⟩
  · exact Interval.le_iff.2 ⟨hs.le_iff_le.1 (by
      rw [hl, hl]; exact (Interval.le_iff.1 (x.map (homOfLE h)).le).1), hs.le_iff_le.1 (by
      rw [hr, hr]; exact (Interval.le_iff.1 (x.map (homOfLE h)).le).2)⟩
  · exact CategoryTheory.Functor.ext (fun i => Interval.ext (hl i) (hr i))
      fun _ _ _ => Subsingleton.elim _ _

/-- Two chains of intervals with one image under injective maps come from a common one. -/
theorem exists_common_chain {k₁ k₂ : ℕ} (θ₁ : (⦋k₁⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (θ₂ : (⦋k₂⦌ : SimplexCategory) ⟶ ⦋n⦌) (h₁ : Function.Injective θ₁.toOrderHom)
    (h₂ : Function.Injective θ₂.toOrderHom) {d : SimplexCategoryᵒᵖ}
    (x₁ : (nerve (Interval.{u} k₁)).obj d) (x₂ : (nerve (Interval.{u} k₂)).obj d)
    (h : (mapNerve θ₁).app d x₁ = (mapNerve θ₂).app d x₂) :
    ∃ (l : ℕ) (γ₁ : (⦋l⦌ : SimplexCategory) ⟶ ⦋k₁⦌) (γ₂ : (⦋l⦌ : SimplexCategory) ⟶ ⦋k₂⦌)
      (y : (nerve (Interval.{u} l)).obj d), γ₁ ≫ θ₁ = γ₂ ≫ θ₂ ∧
        (mapNerve γ₁).app d y = x₁ ∧ (mapNerve γ₂).app d y = x₂ := by
  classical
  let s : Finset (Fin (n + 1)) := Finset.univ.filter fun a =>
    a ∈ Set.range θ₁.toOrderHom ∧ a ∈ Set.range θ₂.toOrderHom
  let x := (mapNerve θ₁).app d x₁
  have hxs : ∀ i, (x.obj i).left ∈ s ∧ (x.obj i).right ∈ s := fun i =>
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨_, rfl⟩, ⟨(x₂.obj i).left,
        (congrArg (fun w => (w.obj i).left) h).symm⟩⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨_, rfl⟩, ⟨(x₂.obj i).right,
        (congrArg (fun w => (w.obj i).right) h).symm⟩⟩⟩
  obtain ⟨l, hl⟩ : ∃ l, s.card = l + 1 :=
    ⟨s.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨_, (hxs 0).1⟩)).symm⟩
  let ψ := s.orderEmbOfFin hl
  choose a ha using fun i => (Finset.mem_filter.1 (s.orderEmbOfFin_mem hl i)).2.1
  choose b hb using fun i => (Finset.mem_filter.1 (s.orderEmbOfFin_mem hl i)).2.2
  have hs₁ := θ₁.toOrderHom.monotone.strictMono_of_injective h₁
  have hs₂ := θ₂.toOrderHom.monotone.strictMono_of_injective h₂
  let γ₁ : (⦋l⦌ : SimplexCategory) ⟶ ⦋k₁⦌ := SimplexCategory.Hom.mk ⟨a, fun i j hij =>
    hs₁.le_iff_le.1 (by rw [ha, ha]; exact ψ.monotone hij)⟩
  let γ₂ : (⦋l⦌ : SimplexCategory) ⟶ ⦋k₂⦌ := SimplexCategory.Hom.mk ⟨b, fun i j hij =>
    hs₂.le_iff_le.1 (by rw [hb, hb]; exact ψ.monotone hij)⟩
  have hγ : γ₁ ≫ θ₁ = γ₂ ≫ θ₂ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => (ha i).trans (hb i).symm))
  have hψ : Set.range (γ₁ ≫ θ₁).toOrderHom = (s : Set (Fin (n + 1))) :=
    (congrArg Set.range (funext ha)).trans (s.range_orderEmbOfFin hl)
  obtain ⟨y, hy⟩ := exists_mapNerve_eq (γ₁ ≫ θ₁)
    (fun i j e => ψ.injective ((ha i).symm.trans (e.trans (ha j)))) x fun i =>
      ⟨hψ.symm ▸ (hxs i).1, hψ.symm ▸ (hxs i).2⟩
  have cancel : ∀ {k : ℕ} (θ : (⦋k⦌ : SimplexCategory) ⟶ ⦋n⦌) (_ : Function.Injective θ.toOrderHom)
      {w w' : (nerve (Interval.{u} k)).obj d}, (mapNerve θ).app d w = (mapNerve θ).app d w' →
      w = w' := fun θ hθ w w' e => CategoryTheory.Functor.ext
    (fun i => Interval.ext (hθ (congrArg (fun v => (v.obj i).left) e))
      (hθ (congrArg (fun v => (v.obj i).right) e))) fun _ _ _ => Subsingleton.elim _ _
  refine ⟨l, γ₁, γ₂, y, hγ, cancel θ₁ h₁ hy, cancel θ₂ h₂ ?_⟩
  rw [hγ] at hy
  exact hy.trans h

/-- A map that is not onto factors through an injective one that is not onto. -/
theorem exists_factor_injective (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (hθ : ¬Function.Surjective θ.toOrderHom) :
    ∃ (l : ℕ) (γ : (⦋m⦌ : SimplexCategory) ⟶ ⦋l⦌) (η : (⦋l⦌ : SimplexCategory) ⟶ ⦋n⦌),
      γ ≫ η = θ ∧ Function.Injective η.toOrderHom ∧ ¬Function.Surjective η.toOrderHom := by
  let i := Limits.image.ι θ
  refine ⟨_, Limits.factorThruImage θ, i, Limits.image.fac θ,
    SimplexCategory.mono_iff_injective.1 inferInstance, fun h => hθ fun y => ?_⟩
  obtain ⟨w, rfl⟩ := h y
  obtain ⟨x, rfl⟩ := SimplexCategory.epi_iff_surjective.1
    (inferInstance : Epi (Limits.factorThruImage θ)) w
  exact ⟨x, (congrArg (fun f => f.toOrderHom x) (Limits.image.fac θ)).symm⟩

/-- The value of the squares on a separated chain of arrows out of one object. -/
theorem squares_value_of_cells
    (hΦσ : ∀ σ, P ◁ constantSquares F σ ≫ Φ = P ◁ (diag (σ ≫ F) ≫ toCell F σ) ≫ G σ)
    {z : (Δ[n] : SSet.{u}) ⟶ arrowsFrom F} {σ : (Δ[0] : SSet.{u}) ⟶ C}
    {c : nerve (Interval.{u} n) ⟶ cells F σ} (hc : c ≫ cellArrows F σ = arrows z) :
    P ◁ (separated n).ι ≫ P ◁ c ≫ G σ = P ◁ Interval.squares z ≫ Φ := by
  have hz : z ≫ arrowsFrom.base F = SSet.stdSimplex.isTerminalObj₀.from _ ≫ σ := by
    rw [← Interval.diagonal_arrows z, ← hc, Category.assoc, Category.assoc, cellArrows_base,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ σ) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨p, x⟩ => ?_
  let s := (Interval.squares z).app d x
  have hs : s.start = SSet.stdSimplex.isTerminalObj₀.from _ ≫ σ := by
    refine (congrArg (SSet.yonedaEquiv.symm ((Interval.lefts n).app d x.1) ≫ ·) hz).trans ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ σ) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let t : (squares (σ ≫ F)).obj d := ⟨SSet.stdSimplex.isTerminalObj₀.from _, s.cylinder, s.target,
    by rw [s.ι₀_cylinder, hs, Category.assoc], s.ι₁_cylinder⟩
  have ht : (constantSquares F σ).app d t = s := Square.ext hs.symm rfl rfl
  have hc' : (toCell F σ).app d ((diag (σ ≫ F)).app d t) = c.app d x.1 := by
    refine cellArrows_injective σ d ?_
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (constantSquares_diag σ) d) t :).symm.trans ?_
    change (diag F).app d ((constantSquares F σ).app d t) = (c ≫ cellArrows F σ).app d x.1
    rw [ht, hc]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Interval.squares_diag z) d) x :)
  let y : (P ⊗ squares (σ ≫ F)).obj d := (p, t)
  have h := (ConcreteCategory.congr_hom (NatTrans.congr_app (hΦσ σ) d) y :)
  refine Eq.trans ?_ ((h.symm.trans rfl).trans (congrArg (fun w => Φ.app d (p, w)) ht))
  exact congrArg (fun w => (G σ).app d (p, w)) hc'.symm

/-- The families on the intervals of a simplex of arrows given on all its faces extend. -/
theorem exists_filling [Quasicategory S] [InnerFibration q]
    (hG₀ : G₀ ≫ q = (P'.ι ⊗ₘ arrowsFrom.π F) ≫ u)
    (hG : ∀ σ, G σ ≫ q = P ◁ altSlice.forget _ ≫ u)
    (hG' : ∀ σ, P'.ι ▷ _ ≫ G σ = (P' : SSet.{u}) ◁ cellArrows F σ ≫ G₀)
    (hΦq : Φ ≫ q = P ◁ target F ≫ u)
    (hΦ₀ : P'.ι ▷ _ ≫ Φ = (P' : SSet.{u}) ◁ diag F ≫ G₀)
    (hΦσ : ∀ σ, P ◁ constantSquares F σ ≫ Φ = P ◁ (diag (σ ≫ F) ≫ toCell F σ) ≫ G σ)
    (z : (Δ[n] : SSet.{u}) ⟶ arrowsFrom F)
    (K : ∀ (m : ℕ) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌), ¬Function.Surjective θ.toOrderHom →
      (P ⊗ nerve (Interval.{u} m) ⟶ X))
    (hK : ∀ m θ h, IsFilling u q P' G₀ G Φ (SSet.stdSimplex.map θ ≫ z) (K m θ h))
    (hKmap : ∀ (l m : ℕ) (γ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
      h h', K l (γ ≫ θ) h' = P ◁ mapNerve γ ≫ K m θ h) :
    ∃ K' : P ⊗ nerve (Interval.{u} n) ⟶ X, IsFilling u q P' G₀ G Φ z K' ∧
      ∀ m θ h, P ◁ mapNerve θ ≫ K' = K m θ h := by
  have map_id : ∀ k, mapNerve.{u} (𝟙 (⦋k⦌ : SimplexCategory)) = 𝟙 _ := fun k => rfl
  by_cases hz : ∃ σ, ∃ c : nerve (Interval.{u} n) ⟶ cells F σ, c ≫ cellArrows F σ = arrows z
  · obtain ⟨σ, c, hc⟩ := hz
    refine ⟨P ◁ c ≫ G σ, ⟨?_, ?_, squares_value_of_cells hΦσ hc, fun m θ σ' c' hc' => ?_⟩,
      fun m θ h => ?_⟩
    · rw [Category.assoc, hG, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hc, Category.assoc,
        cellArrows_π]
    · rw [← whisker_exchange_assoc, hG', ← MonoidalCategory.whiskerLeft_comp_assoc, hc]
    · have e : c' ≫ cellArrows F σ' = (mapNerve θ ≫ c) ≫ cellArrows F σ := by
        rw [hc', Category.assoc, hc]
      obtain rfl : σ' = σ :=
        eq_of_cellArrows_eq ((Interval.diagonal m).app _ (stdSimplex.obj₀Equiv.symm 0)) e
      rw [cellArrows_cancel e, MonoidalCategory.whiskerLeft_comp_assoc]
    · have h' := (hK m θ h).2.2.2 m (𝟙 _) σ (mapNerve θ ≫ c)
        (by rw [Category.assoc, hc, map_id, Category.id_comp, Interval.map_arrows])
      rw [map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h'
      rw [h', MonoidalCategory.whiskerLeft_comp_assoc]
  have hcongr : ∀ m (θ θ' : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) h h', θ = θ' →
      K m θ h = K m θ' h' := fun m θ θ' h h' e => by subst e; rfl
  let ι := Option (Σ m, {θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌ //
    Function.Injective θ.toOrderHom ∧ ¬Function.Surjective θ.toOrderHom})
  let W : ι → SSet.{u} := fun i => i.elim (P ⊗ (separated.{u} n : SSet.{u}))
    fun θ => P ⊗ nerve (Interval.{u} θ.1)
  let w : ∀ i, W i ⟶ P ⊗ nerve (Interval.{u} n) := fun i => match i with
    | none => P ◁ (separated n).ι
    | some θ => P ◁ mapNerve θ.2.1
  let g : ∀ i, W i ⟶ X := fun i => match i with
    | none => P ◁ Interval.squares z ≫ Φ
    | some θ => K θ.1 θ.2.1 θ.2.2.2
  let A : (P ⊗ nerve (Interval.{u} n)).Subcomplex := P'.preimage (fst _ _)
  let A' : (P ⊗ nerve (Interval.{u} n)).Subcomplex := P'.unionProd (Interval.boundary n)
  let toP : (A : SSet.{u}) ⟶ (P' : SSet.{u}) := Subcomplex.lift (A.ι ≫ fst _ _) (by
    rintro d _ ⟨x, rfl⟩
    exact x.2)
  let f : (A : SSet.{u}) ⟶ X := lift toP (A.ι ≫ snd _ _ ≫ arrows z) ≫ G₀
  have hcov : ∀ d (x : (P ⊗ nerve (Interval.{u} n)).obj d), x ∈ A'.obj d → x ∉ A.obj d →
      ∃ i, ∃ a : (W i).obj d, (w i).app d a = x := fun d ⟨p, x⟩ hx hxA => by
    rcases ((Subcomplex.mem_unionProd_iff _ _ _).1 hx).resolve_right hxA with h | ⟨k, hk⟩
    · exact ⟨none, (p, ⟨x, h⟩), rfl⟩
    obtain _ | n := n
    · exact absurd (Subsingleton.elim (α := Fin 1) _ _) (hk _ ⟨0, rfl⟩).1
    · obtain ⟨y, hy⟩ := exists_mapNerve_eq (SimplexCategory.δ k) (Fin.succAbove_right_injective)
        x fun i => ⟨Fin.exists_succAbove_eq (hk _ ⟨i, rfl⟩).1,
          Fin.exists_succAbove_eq (hk _ ⟨i, rfl⟩).2⟩
      refine ⟨some ⟨_, SimplexCategory.δ k, Fin.succAbove_right_injective, fun h => ?_⟩, (p, y),
        Prod.ext rfl hy⟩
      obtain ⟨j, hj⟩ := h k
      exact Fin.succAbove_ne k j hj
  obtain ⟨f', hfA, hfg⟩ := exists_desc_family A A'
    (fun d x hx => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)) w f g
    (fun i d a => by
      rcases i with _ | ⟨m, θ, hθ, hθ'⟩
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (Or.inl a.2.2))
      · refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (Or.inr ?_))
        obtain ⟨k, hk⟩ := not_forall.1 hθ'
        refine ⟨k, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact ⟨fun e => hk ⟨_, e⟩, fun e => hk ⟨_, e⟩⟩)
    hcov
    (fun i d a h => by
      rcases i with _ | ⟨m, θ, hθ, hθ'⟩
      · obtain ⟨p, x⟩ := a
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₀ d)
          ((⟨p, h⟩, (Interval.squares z).app d x) : ((P' : SSet.{u}) ⊗ squares F).obj d) :).trans ?_
        exact congrArg (fun w => G₀.app d (⟨p, h⟩, w))
          (ConcreteCategory.congr_hom (NatTrans.congr_app (Interval.squares_diag z) d) x :)
      · obtain ⟨p, x⟩ := a
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hK m θ hθ').2.1 d)
          ((⟨p, h⟩, x) : ((P' : SSet.{u}) ⊗ nerve (Interval.{u} m)).obj d) :).trans ?_
        exact congrArg (fun w => G₀.app d (⟨p, h⟩, w))
          (ConcreteCategory.congr_hom (NatTrans.congr_app (Interval.map_arrows θ z) d) x :).symm)
    (fun i j d a b hab _ => by
      have mixed : ∀ m (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (hθ : Function.Injective θ.toOrderHom)
          hθ' (p : P.obj d) (x : (separated.{u} n : SSet.{u}).obj d) (p' : P.obj d)
          (y : (nerve (Interval.{u} m)).obj d), (p, x.1) = (p', (mapNerve θ).app d y) →
          (P ◁ Interval.squares z ≫ Φ).app d (p, x) = (K m θ hθ').app d (p', y) := by
        intro m θ hθ hθ' p x p' y e
        obtain rfl : p = p' := congrArg Prod.fst e
        have hy : y ∈ (separated.{u} m).obj d := by
          rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
          have h := x.2 _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
          rw [show x.1 = (mapNerve θ).app d y from congrArg Prod.snd e] at h
          exact (θ.toOrderHom.monotone.strictMono_of_injective hθ).le_iff_le.1 h
        obtain rfl : x = (separatedMap θ).app d ⟨y, hy⟩ := Subtype.ext (congrArg Prod.snd e :)
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (hK m θ hθ').2.2.1 d)
          ((p, ⟨y, hy⟩) : (P ⊗ (separated.{u} m : SSet.{u})).obj d) :).symm
        exact congrArg (fun w => Φ.app d (p, w))
          (ConcreteCategory.congr_hom (NatTrans.congr_app (separatedMap_squares θ z) d) ⟨y, hy⟩ :)
      rcases i with _ | ⟨m, θ, hθ, hθ'⟩ <;> rcases j with _ | ⟨m', η, hη, hη'⟩
      · obtain ⟨p, x⟩ := a
        obtain ⟨p', x'⟩ := b
        obtain rfl : p = p' := congrArg Prod.fst hab
        obtain rfl : x = x' := Subtype.ext (congrArg Prod.snd hab :)
        rfl
      · exact mixed m' η hη hη' a.1 a.2 b.1 b.2 hab
      · exact (mixed m θ hθ hθ' b.1 b.2 a.1 a.2 hab.symm).symm
      · obtain ⟨p, x⟩ := a
        obtain ⟨p', x'⟩ := b
        obtain rfl : p = p' := congrArg Prod.fst hab
        obtain ⟨l, γ₁, γ₂, y, hγ, rfl, rfl⟩ :=
          exists_common_chain θ η hθ hη x x' (congrArg Prod.snd hab :)
        have hl : ¬Function.Surjective (γ₁ ≫ θ).toOrderHom := fun h => hθ' fun k =>
          (h k).imp' (fun i => γ₁.toOrderHom i) fun _ e => e
        have hl' : ¬Function.Surjective (γ₂ ≫ η).toOrderHom := hγ ▸ hl
        exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (hKmap l m γ₁ θ hθ' hl) d)
          ((p, y) : (P ⊗ nerve (Interval.{u} l)).obj d) :).symm.trans
          (by rw [hcongr l _ _ hl hl' hγ])).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (hKmap l m' γ₂ η hη' hl') d)
            ((p, y) : (P ⊗ nerve (Interval.{u} l)).obj d) :))
  have hfq : f' ≫ q = A'.ι ≫ P ◁ (arrows z ≫ arrowsFrom.π F) ≫ u := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, x⟩, hx⟩ => ?_
    by_cases hp : (p, x) ∈ A.obj d
    · refine (congrArg (q.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app hfA d)
        (⟨(p, x), hp⟩ : (A : SSet.{u}).obj d))).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ d)
        ((⟨p, hp⟩, (arrows z).app d x) : ((P' : SSet.{u}) ⊗ arrowsFrom F).obj d) :)
    obtain ⟨i, a, ha⟩ := hcov d (p, x) hx hp
    obtain rfl : p = ((w i).app d a).1 := (congrArg Prod.fst ha).symm
    obtain rfl : x = ((w i).app d a).2 := (congrArg Prod.snd ha).symm
    refine (congrArg (q.app d) (hfg i d a)).trans ?_
    rcases i with _ | ⟨m, θ, hθ, hθ'⟩
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΦq d)
        ((P ◁ Interval.squares z).app d a) :).trans ?_
      refine congrArg (fun w => u.app d (a.1, w)) ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (diag_π (F := F)) d) _ :).symm.trans ?_
      exact congrArg ((arrowsFrom.π F).app d)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Interval.squares_diag z) d) a.2 :)
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hK m θ hθ').1 d) a :).trans ?_
      exact congrArg (fun w => u.app d (a.1, (arrowsFrom.π F).app d w))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Interval.map_arrows θ z) d) a.2 :).symm
  have := (innerAnodyneExtensions_unionProd_ι P' (Interval.boundary n)
    (Interval.innerAnodyneExtensions_boundary n)) q (mem_innerFibrations q)
  have sq : CommSq f' A'.ι q (P ◁ (arrows z ≫ arrowsFrom.π F) ≫ u) := ⟨hfq⟩
  have hface : ∀ m θ (h : ¬Function.Surjective θ.toOrderHom),
      P ◁ mapNerve θ ≫ sq.lift = K m θ h := fun m θ h => by
    obtain ⟨l, γ, η, rfl, hη, hη'⟩ := exists_factor_injective θ h
    have hl : P ◁ mapNerve η ≫ sq.lift = K l η hη' := by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d) ⟨_, _⟩ :).trans
        (hfg (some ⟨l, η, hη, hη'⟩) d a)
    rw [hKmap m l γ η hη' h, ← hl, ← Interval.mapNerve_comp,
      MonoidalCategory.whiskerLeft_comp_assoc]
  refine ⟨sq.lift, ⟨sq.fac_right, ?_, ?_, fun m θ σ c hc => ?_⟩, hface⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d)
      (⟨(a.1.1, a.2), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.1.2)⟩ :
        (A' : SSet.{u}).obj d) :).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfA d)
        (⟨(a.1.1, a.2), a.1.2⟩ : (A : SSet.{u}).obj d) :)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d) ⟨_, _⟩ :).trans
      (hfg none d a)
  · by_cases hθ : Function.Surjective θ.toOrderHom
    · have : Epi θ := SimplexCategory.epi_iff_surjective.2 hθ
      obtain ⟨⟨β, hβ⟩⟩ := isSplitEpi_of_epi θ
      refine absurd ⟨σ, mapNerve β ≫ c, ?_⟩ hz
      rw [Category.assoc, hc, ← Category.assoc, Interval.mapNerve_comp, hβ, map_id,
        Category.id_comp]
    · have h' := (hK m θ hθ).2.2.2 m (𝟙 _) σ c
        (by rw [hc, map_id, Category.id_comp, Interval.map_arrows])
      rw [map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h'
      rw [hface m θ hθ, h']

variable (u q P' G₀ G Φ) in
/-- The simplices of arrows with families on their intervals. -/
def fillings : SSet.{u} where
  obj d := {zK : ((Δ[d.unop.len] : SSet.{u}) ⟶ arrowsFrom F) ×
      (P ⊗ nerve (Interval.{u} d.unop.len) ⟶ X) // IsFilling u q P' G₀ G Φ zK.1 zK.2}
  map {d d'} θ := ↾fun zK =>
    ⟨(SSet.stdSimplex.map θ.unop ≫ zK.1.1, P ◁ mapNerve θ.unop ≫ zK.1.2), zK.2.map θ.unop⟩
  map_id d := ConcreteCategory.hom_ext _ _ fun zK => by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (· ≫ zK.1.1) (SSet.stdSimplex.map_id _)).trans (Category.id_comp _)
    · exact (congrArg (P ◁ · ≫ zK.1.2) (show mapNerve.{u} (𝟙 d.unop) = 𝟙 _ from rfl)).trans
        (by rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; rfl)
  map_comp θ η := ConcreteCategory.hom_ext _ _ fun zK => by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (· ≫ zK.1.1) (SSet.stdSimplex.{u}.map_comp η.unop θ.unop)).trans
        (Category.assoc _ _ _)
    · exact (congrArg (P ◁ · ≫ zK.1.2) (show mapNerve.{u} (η.unop ≫ θ.unop) =
        mapNerve η.unop ≫ mapNerve θ.unop from rfl)).trans
        (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _)

variable (u q P' G₀ G Φ) in
/-- The simplices of arrows under their families. -/
def fillingsProj : fillings u q P' G₀ G Φ ⟶ arrowsFrom F where
  app _ := ↾fun zK => SSet.yonedaEquiv zK.1.1
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun zK =>
    (SSet.yonedaEquiv_naturality θ.unop zK.1.1).symm

/-- The families on intervals form a trivial fibration over the arrows. -/
theorem trivialFibrations_fillingsProj [Quasicategory S] [InnerFibration q]
    (hG₀ : G₀ ≫ q = (P'.ι ⊗ₘ arrowsFrom.π F) ≫ u)
    (hG : ∀ σ, G σ ≫ q = P ◁ altSlice.forget _ ≫ u)
    (hG' : ∀ σ, P'.ι ▷ _ ≫ G σ = (P' : SSet.{u}) ◁ cellArrows F σ ≫ G₀)
    (hΦq : Φ ≫ q = P ◁ target F ≫ u)
    (hΦ₀ : P'.ι ▷ _ ≫ Φ = (P' : SSet.{u}) ◁ diag F ≫ G₀)
    (hΦσ : ∀ σ, P ◁ constantSquares F σ ≫ Φ = P ◁ (diag (σ ≫ F) ≫ toCell F σ) ≫ G σ) :
    trivialFibrations (fillingsProj u q P' G₀ G Φ) := by
  rw [trivialFibrations, SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f z} sq => ?_⟩
  let face : ∀ (m : ℕ) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌), ¬Function.Surjective θ.toOrderHom →
      ((∂Δ[n] : SSet.{u}) _⦋m⦌) := fun m θ h =>
    ⟨stdSimplex.objEquiv.symm θ, h⟩
  have hface : ∀ m θ h, (f.app _ (face m θ h)).1.1 = SSet.stdSimplex.map θ ≫ z := fun m θ h => by
    refine SSet.yonedaEquiv.injective ((ConcreteCategory.congr_hom
      (NatTrans.congr_app sq.w (op ⦋m⦌)) (face m θ h) :).trans ?_)
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
    exact congrArg (z.app _) (SSet.stdSimplex.ext _ _ fun i => rfl)
  obtain ⟨K', hK', hK'f⟩ := exists_filling hG₀ hG hG' hΦq hΦ₀ hΦσ z
    (fun m θ h => (f.app _ (face m θ h)).1.2)
    (fun m θ h => hface m θ h ▸ (f.app _ (face m θ h)).2)
    (fun l m γ θ h h' => congrArg (fun x => x.1.2) ((congrArg (f.app _) (Subtype.ext
      (SSet.stdSimplex.ext _ _ fun i => rfl) :
        face l (γ ≫ θ) h' = (∂Δ[n] : SSet.{u}).map γ.op (face m θ h))).trans
      (NatTrans.naturality_apply f γ.op (face m θ h))))
  let e : (fillings u q P' G₀ G Φ) _⦋n⦌ := ⟨(z, K'), hK'⟩
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm e, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine SSet.hom_ext fun ⟨⟨m⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨x, hx⟩ := x
    obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    refine Subtype.ext (Prod.ext (hface m θ hx).symm ?_)
    exact hK'f m θ hx
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- **A family on all arrows from families on the arrows out of each object.** -/
theorem exists_family_on_arrows [Quasicategory D] [Quasicategory S] [InnerFibration q]
    (hG₀ : G₀ ≫ q = (P'.ι ⊗ₘ arrowsFrom.π F) ≫ u)
    (hG : ∀ σ, G σ ≫ q = P ◁ altSlice.forget _ ≫ u)
    (hG' : ∀ σ, P'.ι ▷ _ ≫ G σ = (P' : SSet.{u}) ◁ cellArrows F σ ≫ G₀)
    (hfill : HasFills (F := F) u q P' G₀ G) :
    ∃ H : P ⊗ arrowsFrom F ⟶ X, H ≫ q = P ◁ arrowsFrom.π F ≫ u ∧
      P'.ι ▷ _ ≫ H = G₀ ∧ ∀ σ, P ◁ cellArrows F σ ≫ H = G σ := by
  obtain ⟨Φ, hΦq, hΦ₀, hΦσ⟩ := exists_family_on_squares hG₀ hG hG' hfill
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations
    (trivialFibrations_fillingsProj hG₀ hG hG' hΦq hΦ₀ hΦσ)
  have hz : ∀ {d} (x : (arrowsFrom F).obj d), (s.app d x).1.1 = SSet.yonedaEquiv.symm x :=
    fun {d} x => (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans
      (congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app hs d) x :))
  let point : ∀ d : SimplexCategoryᵒᵖ, (nerve (Interval.{u} d.unop.len)).obj d := fun d =>
    (Interval.diagonal d.unop.len).app d (stdSimplex.objEquiv.symm (𝟙 d.unop))
  have hpoint : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d'),
      (mapNerve θ.unop).app d' (point d') = (nerve (Interval.{u} d.unop.len)).map θ (point d) :=
    fun θ => CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  let H : P ⊗ arrowsFrom F ⟶ X :=
    { app := fun d => ↾fun y => (s.app d y.2).1.2.app d (y.1, point d)
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun y => by
        change (s.app d' ((arrowsFrom F).map θ y.2)).1.2.app d' (P.map θ y.1, point d') =
          X.map θ ((s.app d y.2).1.2.app d (y.1, point d))
        rw [NatTrans.naturality_apply s θ y.2]
        change (s.app d y.2).1.2.app d' (P.map θ y.1, (mapNerve θ.unop).app d' (point d')) = _
        rw [hpoint]
        exact NatTrans.naturality_apply (s.app d y.2).1.2 θ
          ((y.1, point d) : (P ⊗ nerve (Interval.{u} d.unop.len)).obj d) }
  have harrows : ∀ {d} (x : (arrowsFrom F).obj d),
      (arrows (s.app d x).1.1).app d (point d) = x := fun {d} x => by
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Interval.diagonal_arrows (s.app d x).1.1) d) _ :).trans ?_
    rw [hz]
    exact SSet.yonedaEquiv.apply_symm_apply x
  refine ⟨H, ?_, ?_, fun σ => ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨p, x⟩ => ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (s.app d x).2.1 d)
      ((p, point d) : (P ⊗ nerve (Interval.{u} d.unop.len)).obj d) :).trans ?_
    exact congrArg (fun w => u.app d (p, (arrowsFrom.π F).app d w)) (harrows x)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨p, x⟩ => ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (s.app d x).2.2.1 d)
      ((p, point d) : ((P' : SSet.{u}) ⊗ nerve (Interval.{u} d.unop.len)).obj d) :).trans ?_
    exact congrArg (fun w => G₀.app d (p, w)) (harrows x)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨p, c⟩ => ?_
    let x := (cellArrows F σ).app d c
    have hbase : (SSet.yonedaEquiv.symm x) ≫ arrowsFrom.base F =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ σ := by
      refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
      rw [Equiv.apply_symm_apply]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (cellArrows_base σ) d) c :).trans ?_
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
      obtain ⟨⟨k⟩⟩ := d
      exact congrArg (σ.app _) (SSet.stdSimplex.ext _ _ fun i =>
        Subsingleton.elim (α := Fin 1) _ _)
    obtain ⟨c', hc'⟩ := exists_cells_of_base (arrows (s.app d x).1.1) σ (by
      rw [Interval.arrows_base, hz, hbase, ← Category.assoc]
      exact congrArg (· ≫ σ) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    have h := (s.app d x).2.2.2.2 _ (𝟙 _) σ c'
      (hc'.trans (by rw [show mapNerve.{u} (𝟙 (⦋d.unop.len⦌ : SimplexCategory)) = 𝟙 _ from rfl,
        Category.id_comp]))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h d)
      ((p, point d) : (P ⊗ nerve (Interval.{u} d.unop.len)).obj d) :).trans ?_
    refine congrArg (fun w => (G σ).app d (p, w)) (cellArrows_injective σ d ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hc' d) (point d) :).trans (harrows x)

end FieldTheoryResults.DefectTriple.Squares

end
