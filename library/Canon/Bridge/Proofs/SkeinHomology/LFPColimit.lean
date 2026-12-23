/-
Colimit cocones in a part of a simplicial set that its edges determine.
-/
import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# Colimit cocones in parts determined by edges

Let `i : B ⟶ C` be a monomorphism such that a simplex of `C` comes from `B` once all its edges
do, and the long edge of a triangle does once the two others do.  A cocone in `B` which is a
colimit cocone in `C` is one in `B`, provided that an edge out of its vertex comes from `B` as
soon as its composites with all the legs do.

* `InfinityCat.isColimitCocone_of_comp_mono`: this criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {K B C X : SSet.{u}}

/-- A map whose edges come from a part determined by edges factors through that part. -/
theorem exists_lift_of_forall_edge (i : B ⟶ C) [Mono i]
    (hedge : ∀ {d : SimplexCategoryᵒᵖ} (s : C.obj d),
      (∀ e : ⦋1⦌ ⟶ d.unop, C.map e.op s ∈ (Subcomplex.range i).obj _) →
        s ∈ (Subcomplex.range i).obj d)
    (f : X ⟶ C) (h : ∀ e : X _⦋1⦌, f.app _ e ∈ (Subcomplex.range i).obj _) :
    ∃ g : X ⟶ B, g ≫ i = f := by
  have hf : Subcomplex.range f ≤ Subcomplex.range i := by
    rintro d _ ⟨x, rfl⟩
    refine hedge _ fun e => ?_
    rw [← NatTrans.naturality_apply]
    exact h _
  refine ⟨Subcomplex.lift f hf ≫ inv (Subfunctor.toRange i), ?_⟩
  rw [Category.assoc, (IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι i).symm]
  exact Subcomplex.lift_ι _ _

/-- A cocone in a part determined by edges is a colimit cocone there if it is one in the whole
and edges out of its vertex are detected on the legs. -/
theorem isColimitCocone_of_comp_mono (i : B ⟶ C) [Mono i]
    (hedge : ∀ {d : SimplexCategoryᵒᵖ} (s : C.obj d),
      (∀ e : ⦋1⦌ ⟶ d.unop, C.map e.op s ∈ (Subcomplex.range i).obj _) →
        s ∈ (Subcomplex.range i).obj d)
    (htri : ∀ t : C _⦋2⦌, C.δ 2 t ∈ (Subcomplex.range i).obj _ →
      C.δ 0 t ∈ (Subcomplex.range i).obj _ → C.δ 1 t ∈ (Subcomplex.range i).obj _)
    {h : K ⊗ Δ[1] ⟶ B} {x : B _⦋0⦌} (hc : IsColimitCocone (h ≫ i) (i.app _ x))
    (hdetect : ∀ f : C _⦋1⦌, C.δ 1 f = i.app _ x →
      C.δ 0 f ∈ (Subcomplex.range i).obj _ →
      (∀ a : K _⦋0⦌, ∃ t : C _⦋2⦌,
        C.δ 2 t = (h ≫ i).app _ ((K.σ 0 a, SSet.yonedaEquiv (𝟙 Δ[1])) : (K ⊗ Δ[1]) _⦋1⦌) ∧
        C.δ 0 t = f ∧ C.δ 1 t ∈ (Subcomplex.range i).obj _) →
      f ∈ (Subcomplex.range i).obj _) :
    IsColimitCocone h x := by
  obtain ⟨hxC, hinit⟩ := hc
  have hx : ι₁ ≫ h = SSet.const x := by
    rw [← cancel_mono i, Category.assoc, hxC, SSet.const_comp]
  refine ⟨hx, fun n σ hσ => ?_⟩
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  have hp : (ι₀ ≫ h) ≫ i = ι₀ ≫ h ≫ i := Category.assoc _ _ _
  obtain ⟨τ, hτ⟩ := hinit n (altSlice.lift G v h₀ h₁ ≫ altSlice.postcomp i hp) (by
    refine (congrArg ((altSlice.postcomp i hp).app (op ⦋0⦌)) hσ).trans ?_
    exact altSlice.obj_ext (Category.assoc _ _ _) (SSet.const_comp _ _))
  obtain ⟨G', v', h₀', h₁', rfl⟩ := altSlice.exists_lift_eq τ
  rw [altSlice.comp_lift, altSlice.lift_postcomp] at hτ
  obtain ⟨hG, hv⟩ := altSlice.eq_of_lift_eq hτ
  -- the values on the vertices and on the boundary
  have hmem0 (q : (Δ[n + 1] : SSet.{u}) _⦋0⦌) :
      q ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.boundary_obj_eq_univ 0 (n + 1) n.succ_pos]
    trivial
  have hGS {d : SimplexCategoryᵒᵖ} (e : K.obj d) (q : (Δ[n + 1] : SSet.{u}).obj d)
      (hq : q ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d)
      (r : (Δ[1] : SSet.{u}).obj d) :
      G'.app d ((e, q), r) ∈ (Subcomplex.range i).obj d :=
    ⟨G.app d ((e, ⟨q, hq⟩), r), (congrArg (fun φ : (K ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ C =>
      φ.app d ((e, ⟨q, hq⟩), r)) hG).symm⟩
  have hlow {d : SimplexCategoryᵒᵖ} (e : K.obj d) (q : (Δ[n + 1] : SSet.{u}).obj d) :
      G'.app d ((e, q), endSimplex d 0) ∈ (Subcomplex.range i).obj d :=
    ⟨(ι₀ ≫ h).app d e, (congrArg (fun φ : K ⊗ Δ[n + 1] ⟶ C => φ.app d (e, q)) h₀').symm⟩
  have hhigh {d : SimplexCategoryᵒᵖ} (e : K.obj d) (q : (Δ[n + 1] : SSet.{u}).obj d) :
      G'.app d ((e, q), endSimplex d 1) = v'.app d q :=
    congrArg (fun φ : K ⊗ Δ[n + 1] ⟶ C => φ.app d (e, q)) h₁'
  -- the edges over the interval
  have hdiag (e : K _⦋1⦌) (q : (Δ[n + 1] : SSet.{u}) _⦋1⦌) :
      G'.app _ ((e, q), SSet.yonedaEquiv (𝟙 Δ[1])) ∈ (Subcomplex.range i).obj _ := by
    let Y : SSet.{u} := (K ⊗ Δ[n + 1]) ⊗ Δ[1]
    let t : Y _⦋2⦌ := ((K.σ 1 e, (Δ[n + 1] : SSet.{u}).σ 1 q),
      (Δ[1] : SSet.{u}).σ 0 (SSet.yonedaEquiv (𝟙 Δ[1])))
    have h₁t : Y.δ 1 t = ((e, q), SSet.yonedaEquiv (𝟙 Δ[1])) :=
      Prod.ext (Prod.ext (SSet.δ_comp_σ_self_apply (S := K) 1 e)
        (SSet.δ_comp_σ_self_apply (S := (Δ[n + 1] : SSet.{u})) 1 q))
        (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    have h₂t : Y.δ 2 t = ((K.δ 2 (K.σ 1 e), (Δ[n + 1] : SSet.{u}).δ 2
        ((Δ[n + 1] : SSet.{u}).σ 1 q)), endSimplex _ 0) :=
      Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    have h₀t : Y.δ 0 t = ((K.δ 0 (K.σ 1 e), (Δ[n + 1] : SSet.{u}).σ 0
        ((Δ[n + 1] : SSet.{u}).δ 0 q)), SSet.yonedaEquiv (𝟙 Δ[1])) :=
      Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl))
        (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    have key (j : Fin 3) {z : Y _⦋1⦌} (hz : Y.δ j t = z) :
        C.δ j (G'.app _ t) = G'.app _ z :=
      (SSet.δ_naturality_apply G' j t).symm.trans (congrArg (G'.app _) hz)
    refine key 1 h₁t ▸ htri _ (key 2 h₂t ▸ hlow _ _) (key 0 h₀t ▸ hGS _ _ ?_ _)
    exact (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).map _ (hmem0 _)
  -- the edges of the apex
  have hvS (q : (Δ[n + 1] : SSet.{u}) _⦋1⦌) : v'.app _ q ∈ (Subcomplex.range i).obj _ := by
    by_cases hq : q ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌)
    · exact ⟨v.app _ ⟨q, hq⟩,
        (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C => φ.app _ ⟨q, hq⟩) hv).symm⟩
    obtain rfl : n = 0 := by
      by_contra hn
      refine hq ?_
      rw [SSet.boundary_obj_eq_univ 1 (n + 1) (by omega)]
      trivial
    have hq01 : q 0 = (0 : Fin 2) ∧ q 1 = (1 : Fin 2) := by
      have hle : q 0 ≤ q 1 := SSet.stdSimplex.monotone_apply q (by decide)
      have hs : Function.Surjective ⇑(SSet.stdSimplex.asOrderHom q) := by
        by_contra hns
        exact hq hns
      obtain ⟨j₀, hj₀⟩ := hs (0 : Fin 2)
      obtain ⟨j₁, hj₁⟩ := hs (1 : Fin 2)
      have key : ∀ a b : Fin 2, a ≤ b → (a = 0 ∨ b = 0) → (a = 1 ∨ b = 1) → a = 0 ∧ b = 1 := by
        decide
      refine key _ _ hle ?_ ?_
      · fin_cases j₀ <;> [exact Or.inl hj₀; exact Or.inr hj₀]
      · fin_cases j₁ <;> [exact Or.inl hj₁; exact Or.inr hj₁]
    refine hdetect _ ?_ ?_ fun a => ?_
    · rw [← SSet.δ_naturality_apply]
      have hv0 : (Δ[0 + 1] : SSet.{u}).δ 1 q = (boundaryVertex 0 0).1 :=
        SSet.stdSimplex.ext _ _ fun j => by fin_cases j; exact hq01.1
      rw [hv0]
      have hx' : v.app _ (boundaryVertex 0 0) = x := by
        have e := congrArg (fun s : (altSlice (ι₀ ≫ h)) _⦋0⦌ => SSet.yonedaEquiv s.1.2) hσ
        refine Eq.trans ?_ (e.trans (SSet.yonedaEquiv_const x))
        exact ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg (fun z => v.app _ z) (Equiv.apply_symm_apply _ _))).symm
      exact (congrArg (fun φ : (∂Δ[0 + 1] : SSet.{u}) ⟶ C => φ.app _ (boundaryVertex 0 0)) hv).trans
        (congrArg (i.app _) hx')
    · rw [← SSet.δ_naturality_apply]
      exact ⟨v.app _ ⟨_, hmem0 _⟩,
        (congrArg (fun φ : (∂Δ[0 + 1] : SSet.{u}) ⟶ C => φ.app _ ⟨_, hmem0 _⟩) hv).symm⟩
    · let Y : SSet.{u} := (K ⊗ Δ[0 + 1]) ⊗ Δ[1]
      let t : Y _⦋2⦌ := ((K.σ 0 (K.σ 0 a), (Δ[0 + 1] : SSet.{u}).σ 0 q),
        (Δ[1] : SSet.{u}).σ 1 (SSet.yonedaEquiv (𝟙 Δ[1])))
      have h₂t : Y.δ 2 t = ((K.σ 0 a, (Δ[0 + 1] : SSet.{u}).σ 0 (boundaryVertex 0 0).1),
          SSet.yonedaEquiv (𝟙 Δ[1])) := by
        refine Prod.ext (Prod.ext ?_ ?_) (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
        · change K.map _ (K.map _ (K.map _ a)) = K.map _ a
          rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
          exact congrArg (fun g => K.map g a) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
        · exact SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> exact hq01.1
      have h₀t : Y.δ 0 t = ((K.δ 0 (K.σ 0 (K.σ 0 a)), q), endSimplex _ 1) := by
        refine Prod.ext (Prod.ext rfl ?_) (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
        exact SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl
      have h₁t : Y.δ 1 t = ((K.δ 1 (K.σ 0 (K.σ 0 a)), q), SSet.yonedaEquiv (𝟙 Δ[1])) :=
        Prod.ext (Prod.ext rfl (SSet.δ_comp_σ_succ_apply (S := (Δ[0 + 1] : SSet.{u})) 0 q))
          (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
      refine ⟨G'.app _ t, ?_, ?_, ?_⟩
      · rw [← SSet.δ_naturality_apply]
        refine (congrArg (G'.app _) h₂t).trans ?_
        have e := congrArg
          (fun s : (altSlice (ι₀ ≫ h)) _⦋0⦌ => s.1.1.app (op ⦋1⦌)
            ((K.σ 0 a, (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)),
              SSet.yonedaEquiv (𝟙 Δ[1]))) hσ
        exact (congrArg (fun φ : (K ⊗ (∂Δ[0 + 1] : SSet.{u})) ⊗ Δ[1] ⟶ C => φ.app _
            ((K.σ 0 a, (∂Δ[0 + 1] : SSet.{u}).σ 0 (boundaryVertex 0 0)),
              SSet.yonedaEquiv (𝟙 Δ[1]))) hG).trans (congrArg (i.app _) e)
      · rw [← SSet.δ_naturality_apply]
        exact (congrArg (G'.app _) h₀t).trans (hhigh _ _)
      · rw [← SSet.δ_naturality_apply]
        exact h₁t.symm ▸ hdiag _ _
  -- the cylinder
  have hall (z : ((K ⊗ Δ[n + 1]) ⊗ Δ[1]) _⦋1⦌) :
      G'.app _ z ∈ (Subcomplex.range i).obj _ := by
    obtain ⟨⟨e, q⟩, r⟩ := z
    have hr : r = endSimplex _ 0 ∨ r = endSimplex _ 1 ∨ r = SSet.yonedaEquiv (𝟙 Δ[1]) := by
      have hle : r 0 ≤ r 1 := SSet.stdSimplex.monotone_apply r (by decide)
      have key : ∀ a b : Fin 2, a ≤ b → (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1) := by
        decide
      rcases key _ _ hle with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      exacts [Or.inl (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> assumption),
        Or.inr (Or.inl (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> assumption)),
        Or.inr (Or.inr (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> assumption))]
    rcases hr with rfl | rfl | rfl
    exacts [hlow e q, hhigh e q ▸ hvS q, hdiag e q]
  obtain ⟨G'', hG''⟩ := exists_lift_of_forall_edge i hedge G' hall
  obtain ⟨v'', hv''⟩ := exists_lift_of_forall_edge i hedge v' hvS
  refine ⟨altSlice.lift G'' v'' ?_ ?_, ?_⟩
  · rw [← cancel_mono i, Category.assoc, hG'', h₀']
    simp
  · rw [← cancel_mono i, Category.assoc, hG'', h₁', Category.assoc, hv'']
  · rw [altSlice.comp_lift]
    have hG₂ : ((K ◁ (∂Δ[n + 1]).ι) ▷ Δ[1]) ≫ G'' = G := by
      rw [← cancel_mono i, Category.assoc, hG'', hG]
    have hv₂ : (∂Δ[n + 1]).ι ≫ v'' = v := by
      rw [← cancel_mono i, Category.assoc, hv'', hv]
    simp only [hG₂, hv₂]

end InfinityCat

end
