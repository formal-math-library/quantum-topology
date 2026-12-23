import Canon.Lemmas.FurtherNotions.WeaklyAffine.TrivialAlgebra

/-!
# The trivial algebra is initial

A commutative algebra of a symmetric monoidal infinity-category that sends all maps of pointed
finite sets to coCartesian edges is an initial commutative algebra (Lurie, *Higher algebra*,
Proposition 3.2.1.8).

## Main results

* `ComplementaryLemmas.isStronglyInitial_of_isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace ComplementaryLemmas

/-- A family of sections over the boundary of a simplex extends to the simplex if it does so at an
initial object and the section at the first vertex sends the arrows out of the initial object to
coCartesian edges. -/
theorem exists_extension_sections {J : Type u} [Category.{0} J] {j₀ : J} (h₀ : IsInitial j₀)
    {X : SSet.{u}} {p : X ⟶ nerve J} [InnerFibration p] {n : ℕ}
    (s : nerve J ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X) (hs : s ≫ p = fst _ _) (x : Δ[n + 1] ⟶ X)
    (hx : x ≫ p = SSet.const (nerveEquiv.symm j₀))
    (hsx : atInitial j₀ _ ≫ s = ∂Δ[n + 1].ι ≫ x)
    (hc : ∀ j : J, IsCoCartesianEdge p (s.app _ (((nerve.edgeMk (h₀.to j)).edge,
      (∂Δ[n + 1] : SSet.{u}).σ 0 (boundaryVertex n 0)) :
        (nerve J ⊗ (∂Δ[n + 1] : SSet.{u})) _⦋1⦌))) :
    ∃ w : nerve J ⊗ Δ[n + 1] ⟶ X, w ≫ p = fst _ _ ∧ nerve J ◁ ∂Δ[n + 1].ι ≫ w = s := by
  let z₀ : (nerve J) _⦋0⦌ := nerveEquiv.symm j₀
  let f₁ := nerve J ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  let f₂ := atInitial j₀ (Δ[n + 1] : SSet.{u})
  have : Mono f₁ := mono_whiskerLeft_of_mono _ _
  have : Mono f₂ := mono_of_mono_fac (lift_snd (SSet.const z₀ : _ ⟶ nerve J) (𝟙 _))
  obtain ⟨u, hu₁, hu₂⟩ := exists_map_on_union f₁ f₂ s x fun Δ a b e => by
    have e₁ : a.1 = (SSet.const z₀ : _ ⟶ nerve J).app Δ b := congrArg Prod.fst e
    have e₂ : a.2.1 = b := congrArg Prod.snd e
    have ha : a = (atInitial j₀ (∂Δ[n + 1] : SSet.{u})).app Δ a.2 := Prod.ext e₁ rfl
    rw [ha, ← e₂]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hsx Δ) a.2
  let U : (nerve J ⊗ (Δ[n + 1] : SSet.{u})).Subcomplex := Subcomplex.range f₁ ⊔ Subcomplex.range f₂
  have hU : ∀ b : (nerve J ⊗ (Δ[n + 1] : SSet.{u})) _⦋0⦌, b ∈ U.obj (op ⦋0⦌) := fun b =>
    Or.inl ⟨(b.1, ⟨b.2, by simp [boundary_obj_eq_univ]⟩), rfl⟩
  let g₀ : (U : SSet.{u}) ⊗ Δ[1] ⟶ nerve J ⊗ Δ[n + 1] := U.ι ▷ Δ[1] ≫ familyContraction h₀ _
  have hg : Subcomplex.range g₀ ≤ U := by
    rintro Δ _ ⟨⟨⟨z, hz⟩, e⟩, rfl⟩
    rcases hz with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨((initialContraction h₀).app Δ (a.1, e), a.2), rfl⟩
    · exact Or.inr ⟨b, Prod.ext (initialContraction_app_const h₀ e
          ((SSet.const z₀ : _ ⟶ nerve J).app Δ b)).symm rfl⟩
  let g := Subcomplex.lift g₀ hg
  have hg₀ : ι₀ ≫ g ≫ u = U.ι ≫ snd _ _ ≫ x := by
    have e : (ι₀ : (U : SSet.{u}) ⟶ _) ≫ g =
        U.ι ≫ snd _ _ ≫ Subcomplex.lift f₂ (le_sup_right : Subcomplex.range f₂ ≤ U) := by
      refine (cancel_mono U.ι).1 ?_
      simp only [g, Category.assoc, Subcomplex.lift_ι]
      exact (ι₀_comp_assoc _ _).trans (congrArg (U.ι ≫ ·) (ι₀_familyContraction h₀))
    have e' : Subcomplex.lift f₂ (le_sup_right : Subcomplex.range f₂ ≤ U) ≫ u = x := by
      ext Δ b
      exact hu₂ Δ b _
    rw [← Category.assoc, e, Category.assoc, Category.assoc, e']
  have hg₁ : ι₁ ≫ g = 𝟙 (U : SSet.{u}) := by
    refine (cancel_mono U.ι).1 ?_
    simp only [g, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    exact (ι₁_comp_assoc _ _).trans
      ((congrArg (U.ι ≫ ·) (ι₁_familyContraction h₀)).trans (Category.comp_id _))
  have hup : u ≫ p = U.ι ≫ fst _ _ := by
    ext Δ ⟨z, hz⟩
    rcases id hz with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact (congrArg (p.app Δ) (hu₁ Δ a hz)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hs Δ) a)
    · exact (congrArg (p.app Δ) (hu₂ Δ b hz)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hx Δ) b)
  let v : (nerve J ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ nerve J := familyContraction h₀ _ ≫ fst _ _
  have hgp : (g ≫ u) ≫ p = U.ι ▷ Δ[1] ≫ v := by
    rw [Category.assoc, hup, ← Category.assoc, Subcomplex.lift_ι, Category.assoc]
  obtain ⟨l, hl₁, -, hl₃⟩ := exists_lift_homotopy_zero (p := p) U hU
    (lift (snd _ _) (fst _ _) ≫ g ≫ u) (snd _ _ ≫ x) (lift (snd _ _) (fst _ _) ≫ v)
    (by rw [comp_lift_assoc, lift_snd, lift_fst]; exact hg₀)
    (by rw [Category.assoc, hgp]; rfl)
    (by
      rw [comp_lift_assoc, lift_snd, lift_fst, Category.assoc, hx]
      exact ((congrArg (· ≫ fst _ _) (ι₀_familyContraction h₀)).trans
        ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) (lift_fst _ _)))).symm)
    (fun m b _ hbU => by
      rw [comp_lift_assoc, lift_snd, lift_fst]
      have hb : (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.2 =
          (boundaryVertex n 0).1 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
          by_contra h
          exact hbU (Or.inl ⟨(b.1, ⟨b.2, h⟩), rfl⟩)
        obtain ⟨i, hi⟩ := hs 0
        refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ => ?_)))
        exact le_antisymm (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i)).trans hi.le)
          (Fin.zero_le _)
      obtain ⟨j, hj⟩ := nerveEquiv.symm.surjective
        ((nerve J).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1)
      have hk : (nerve J ⊗ (Δ[n + 1] : SSet.{u})).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b =
          (nerveEquiv.symm j, (boundaryVertex n 0).1) := Prod.ext hj.symm hb
      refine (congrArg (IsCoCartesianEdge p) ?_).mp (hc j)
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      refine (hu₁ _ _ (Or.inl ⟨_, rfl⟩)).symm.trans (congrArg (u.app _) (Subtype.ext ?_))
      exact (component_familyContraction h₀ j (boundaryVertex n 0).1).symm.trans
        (congrArg (fun z : (nerve J ⊗ (Δ[n + 1] : SSet.{u})) _⦋0⦌ =>
          SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ familyContraction h₀ _)) hk).symm)
  have hw : U.ι ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l = u := by
    have h := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (U : SSet.{u})) ≫ ·) hl₁
    rw [comp_lift_assoc, lift_snd, lift_fst] at h
    exact h.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ u) hg₁).trans (Category.id_comp u)))
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l, ?_, ?_⟩
  · rw [Category.assoc, hl₃, comp_lift_assoc, lift_snd, lift_fst]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) (ι₁_familyContraction h₀))).trans
      (Category.id_comp _)
  · ext Δ a
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hw Δ) ⟨_, Or.inl ⟨a, rfl⟩⟩).trans
      (hu₁ Δ a _)

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- The constant family of identities. -/
theorem curry_fst (K T : SSet.{u}) :
    MonoidalClosed.curry (fst K T) = SSet.const (homVertexEquiv K K (𝟙 K)) := by
  ext m t
  apply Functor.functorHom_ext
  intro Y f
  rfl

/-- **The trivial algebra is initial.** -/
theorem isStronglyInitial_of_isCoCartesianEdge {A : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌}
    (hA : ∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj A).app _ e)) :
    IsStronglyInitial A := by
  intro n σ hσ
  let q : C.total ⟶ nerve FinPtd.{u} := C.proj
  have : InnerFibration q := C.isSymmetricMonoidal.isCoCartesianFibration.1
  let c : (∂Δ[n + 1] : SSet.{u}) ⟶ _ := σ ≫ (operadAlgebras (𝟙 NFin.{u}) C.proj).ι
  let s : nerve FinPtd.{u} ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ C.total := MonoidalClosed.uncurry c
  let v : ((ihom NFin.{u}).obj NFin.{u}) _⦋0⦌ := homVertexEquiv _ _ (𝟙 _)
  have hc : c ≫ (ihom NFin.{u}).map C.proj = SSet.const v := by
    have h := congrArg (σ ≫ Subcomplex.homOfLE (inf_le_left : operadAlgebras (𝟙 _) C.proj ≤ _) ≫ ·)
      (fibre_ι_comp ((ihom NFin.{u}).map C.proj) v)
    exact h.trans ((congrArg (σ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
  have hs : s ≫ q = fst _ _ := (MonoidalClosed.uncurry_natural_right c C.proj).symm.trans
    ((congrArg MonoidalClosed.uncurry (hc.trans (curry_fst _ _).symm)).trans
      (MonoidalClosed.uncurry_curry _))
  have hv : lift (𝟙 NFin.{u}) (SSet.const (boundaryVertex n 0)) ≫ s = algebraSection C.proj A :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry c _).symm.trans
      (congrArg (fun a : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌ => algebraSection C.proj a) hσ)
  obtain ⟨x, hx⟩ := Operators.exists_extension_fibre_zero C ∂Δ[n + 1].ι
    (Subcomplex.lift (atInitial (FinPtd.of.{u} 0) _ ≫ s) (range_le_fibre C.proj (NFin.pt 0) _
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans (lift_fst _ _)))))
  obtain ⟨w, hw, hws⟩ := exists_extension_sections (p := q) FinPtd.isInitialZero.{u} s hs
    (x ≫ (fibre C.proj (NFin.pt 0)).ι)
    ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (fibre_ι_comp C.proj _)).trans
      (SSet.comp_const _ _)))
    ((Subcomplex.lift_ι _ _).symm.trans ((congrArg (· ≫ (fibre C.proj (NFin.pt 0)).ι) hx.symm).trans
      (Category.assoc _ _ _)))
    fun j => by
      refine (congrArg (IsCoCartesianEdge C.proj) ?_).mp
        (hA (nerve.edgeMk (FinPtd.isInitialZero.to j)).edge)
      rw [← hv]
      rfl
  have hwc : ∂Δ[n + 1].ι ≫ MonoidalClosed.curry w = c :=
    (MonoidalClosed.curry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.curry hws).trans (MonoidalClosed.curry_uncurry c))
  have hle : Subcomplex.range (MonoidalClosed.curry w) ≤ operadAlgebras (𝟙 NFin.{u}) C.proj := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun t => ?_)
    · exact (MonoidalClosed.curry_natural_right _ _).symm.trans
        ((congrArg MonoidalClosed.curry hw).trans (curry_fst _ _))
    · have ht := ConcreteCategory.congr_hom (NatTrans.congr_app hwc (op ⦋0⦌))
        ⟨t, by simp [boundary_obj_eq_univ]⟩
      exact (congrArg (· ∈ _) ht).mpr ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ _).2.2)
  exact ⟨Subcomplex.lift _ hle, (cancel_mono (operadAlgebras (𝟙 NFin.{u}) C.proj).ι).1
    ((Category.assoc _ _ _).trans
      ((congrArg (∂Δ[n + 1].ι ≫ ·) (Subcomplex.lift_ι _ _)).trans hwc))⟩

end ComplementaryLemmas
