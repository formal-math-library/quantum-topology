/-
Slices of coCartesian fibrations and their fibres over the identity.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence
import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal

/-!
# Slices of coCartesian fibrations

For a coCartesian fibration `p : X ⟶ S` and a vertex `x` the map of slices
`X_{/x} ⟶ S_{/p x}` is a coCartesian fibration: a horn in the slice is a horn one dimension up in
`X` once its last face is filled.  The same holds on a part of the slice on vertices with a
property that some coCartesian lifts keep.  As the slice of `S` contracts onto the identity of
`p x`,
the simplices over that identity are then right anodyne in this part, the inclusion of a
reflective part being final.

See more: Lurie, *Higher topos theory*, Propositions 2.4.3.1, 2.4.3.2 and 4.1.2.15.

## Main results

* `SSet.overVertex.exists_lift_horn_mapTo`
* `InfinityCat.isCoCartesianFibration_slicePart`
* `InfinityCat.rightAnodyne_fibre_slicePart`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

variable {X S : SSet.{u}} {p : X ⟶ S} {x : X _⦋0⦌}

/-- A horn in a slice over a horn of the slice of the base extends to a simplex over it if the
horn below has a filler and the horn one dimension up which has this filler as last face has
one. -/
theorem overVertex.exists_lift_horn_mapTo {n : ℕ} {i : Fin (n + 2)}
    (f : (Λ[n + 1, i] : SSet.{u}) ⟶ overVertex x) (g : Δ[n + 1] ⟶ overVertex (p.app _ x))
    (w : f ≫ mapTo p x = Λ[n + 1, i].ι ≫ g)
    (h₁ : ∀ t : Δ[n + 1] ⟶ S, (f ≫ forget x) ≫ p = Λ[n + 1, i].ι ≫ t →
      ∃ s : Δ[n + 1] ⟶ X, Λ[n + 1, i].ι ≫ s = f ≫ forget x ∧ s ≫ p = t)
    (h₂ : ∀ (s : Δ[n + 1] ⟶ X) (σ₀ : (Λ[n + 2, i.castSucc] : SSet.{u}) ⟶ X)
      (τ : Δ[n + 2] ⟶ S), Λ[n + 1, i].ι ≫ s = f ≫ forget x →
        horn.ι i.castSucc (Fin.last _) (Fin.castSucc_lt_last i).ne' ≫ σ₀ = s →
        σ₀ ≫ p = Λ[n + 2, i.castSucc].ι ≫ τ →
        ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, i.castSucc].ι ≫ σ = σ₀ ∧ σ ≫ p = τ) :
    ∃ l : Δ[n + 1] ⟶ overVertex x, Λ[n + 1, i].ι ≫ l = f ∧ l ≫ mapTo p x = g := by
  obtain ⟨s, hs₀, hsp⟩ := h₁ (g ≫ forget _) (by
    rw [Category.assoc, ← mapTo_forget, reassoc_of% w])
  let face := fun (j : Fin (n + 2)) (hj : j ≠ i) ↦ f.app _ (horn.face i j hj)
  have hι : ∀ j hj, Λ[n + 1, i].ι.app _ (horn.face i j hj) = yonedaEquiv (stdSimplex.δ j) :=
    fun _ _ ↦ rfl
  have hface : ∀ j hj, (forget x).app _ (face j hj) = X.δ j (yonedaEquiv s) := fun j hj ↦ by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hs₀.symm (op ⦋n⦌))
      (horn.face i j hj)).trans ?_
    show s.app _ (Λ[n + 1, i].ι.app _ (horn.face i j hj)) = _
    rw [hι, ← yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp]
  have hbase : ∀ j hj, p.app _ (face j hj).1 = S.δ j.castSucc (yonedaEquiv g).1 := fun j hj ↦ by
    refine (congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋n⦌))
      (horn.face i j hj))).trans ?_
    show (g.app _ (Λ[n + 1, i].ι.app _ (horn.face i j hj))).1 = _
    rw [hι, ← yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, overVertex.δ_val]
  -- the faces of the horn one dimension up
  let F : ∀ j : Fin (n + 3), j ≠ i.castSucc → (Δ[n + 1] ⟶ X) := fun j hj ↦
    if h : j = Fin.last (n + 2) then s
    else yonedaEquiv.symm (face (j.castPred h) fun e ↦ hj (by rw [← e, Fin.castSucc_castPred])).1
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hjl : j ≠ Fin.last (n + 2) := Fin.ne_last_of_lt hjk
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last hjl
    have hj' : j ≠ i := fun e ↦ hj (congrArg Fin.castSucc e)
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    simp only [F, dif_neg hjl, Fin.castPred_castSucc, Equiv.apply_symm_apply]
    by_cases hkl : k = Fin.last (n + 2)
    · subst hkl
      rw [dif_pos rfl]
      refine Eq.trans ?_ (hface j hj')
      rw [overVertex.forget_app_eq_δ]
      rfl
    obtain ⟨k, rfl⟩ := k.eq_castSucc_of_ne_last hkl
    have hk' : k ≠ i := fun e ↦ hk (congrArg Fin.castSucc e)
    simp only [dif_neg hkl, Fin.castPred_castSucc, Equiv.apply_symm_apply]
    obtain _ | n := n
    · exfalso
      have h₀ : (j : ℕ) ≠ i := fun e ↦ hj' (Fin.ext e)
      have h₁ : (k : ℕ) ≠ i := fun e ↦ hk' (Fin.ext e)
      have : (j : ℕ) < k := hjk
      omega
    have hk₀ : k ≠ 0 := Fin.ne_zero_of_lt (show j < k from hjk)
    have hjl' : j ≠ Fin.last (n + 2) := Fin.ne_last_of_lt (show j < k from hjk)
    have key : (overVertex x).δ (k.pred hk₀) (face j hj') =
        (overVertex x).δ (j.castPred hjl') (face k hk') := by
      simp only [face, ← δ_naturality_apply]
      refine congrArg (f.app _) (Subtype.ext ?_)
      show (Δ[n + 2] : SSet.{u}).δ (k.pred hk₀) (yonedaEquiv (stdSimplex.δ j)) =
        (Δ[n + 2] : SSet.{u}).δ (j.castPred hjl') (yonedaEquiv (stdSimplex.δ k))
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
      refine congrArg yonedaEquiv ?_
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last hjl'
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero hk₀
      rw [Fin.pred_succ, Fin.castPred_castSucc]
      exact (stdSimplex.δ_comp_δ (Fin.castSucc_lt_succ_iff.1
          (show j.castSucc < k.succ from hjk))).symm
    have h := congrArg Subtype.val key
    rw [overVertex.δ_val, overVertex.δ_val] at h
    refine Eq.trans ?_ (h.trans ?_) <;> exact congrArg (fun a ↦ X.δ a _) (Fin.ext rfl)
  obtain ⟨σ, hσ, hσp⟩ := h₂ s hF.desc (yonedaEquiv.symm (yonedaEquiv g).1) hs₀
    ((hF.ι_desc _ _).trans (dif_pos rfl)) (horn.hom_ext' fun j hj ↦ by
      rw [← Category.assoc, hF.ι_desc, ← Category.assoc, horn.ι_ι]
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      by_cases hjl : j = Fin.last (n + 2)
      · subst hjl
        simp only [F, dif_pos]
        rw [← yonedaEquiv_comp, hsp, yonedaEquiv_comp]
        exact overVertex.forget_app_eq_δ _
      · simp only [F, dif_neg hjl, Equiv.apply_symm_apply]
        refine (hbase _ _).trans ?_
        rw [Fin.castSucc_castPred])
  let t := yonedaEquiv σ
  have hs : ∀ j hj, X.δ j t = yonedaEquiv (F j hj) := fun j hj ↦ by
    rw [← hF.ι_desc j hj, ← hσ, ← Category.assoc, horn.ι_ι]
    exact (stdSimplex.yonedaEquiv_δ_comp σ j).symm
  -- some face fixes the last vertex
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := exists_ne i
  have hj₀' : j₀.castSucc ≠ i.castSucc := fun e ↦ hj₀ (Fin.castSucc_injective _ e)
  have hlast : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last _)).op t = x := by
    have e : SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last _) =
        SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _) ≫ SimplexCategory.δ j₀.castSucc := by
      ext k : 3
      exact (Fin.succAbove_ne_last_last (Fin.castSucc_lt_last j₀).ne).symm
    rw [e, op_comp, Functor.map_comp_apply]
    refine (congrArg _ (hs j₀.castSucc hj₀')).trans ?_
    simp only [F, dif_neg (Fin.castSucc_lt_last j₀).ne, Fin.castPred_castSucc,
      Equiv.apply_symm_apply]
    exact (face j₀ hj₀).2
  refine ⟨yonedaEquiv.symm (⟨t, hlast⟩ : (overVertex x) _⦋n + 1⦌), ?_, ?_⟩
  · refine horn.hom_ext _ _ fun j hj ↦ ?_
    refine Eq.trans (b := (overVertex x).δ j ⟨t, hlast⟩) ?_ ?_
    · rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hι, ← yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg _ (Equiv.apply_symm_apply _ _)
    refine Subtype.ext ((overVertex.δ_val j _).trans ?_)
    have hj' : j.castSucc ≠ i.castSucc := fun e ↦ hj (Fin.castSucc_injective _ e)
    refine (hs j.castSucc hj').trans ?_
    simp only [F, dif_neg (Fin.castSucc_lt_last j).ne, Fin.castPred_castSucc,
      Equiv.apply_symm_apply]
    rfl
  · refine yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans (Subtype.ext ?_)
    exact (yonedaEquiv_comp σ p).symm.trans
      ((congrArg yonedaEquiv hσp).trans (Equiv.apply_symm_apply _ _))

/-- A map into a simplicial set lands in a full subcomplex when the vertices of its image on a
subcomplex with all vertices do. -/
theorem exists_lift_fullSubcomplex {Y : SSet.{u}} {Q : Y _⦋0⦌ → Prop} {n : ℕ} {i : Fin (n + 3)}
    (f : (Λ[n + 2, i] : SSet.{u}) ⟶ (Y.fullSubcomplex_o Q : SSet.{u})) (l : Δ[n + 2] ⟶ Y)
    (h : Λ[n + 2, i].ι ≫ l = f ≫ (Y.fullSubcomplex_o Q).ι) :
    ∃ l' : Δ[n + 2] ⟶ (Y.fullSubcomplex_o Q : SSet.{u}),
      Λ[n + 2, i].ι ≫ l' = f ∧ l' ≫ (Y.fullSubcomplex_o Q).ι = l := by
  refine ⟨Subfunctor.lift l ?_, (cancel_mono (Y.fullSubcomplex_o Q).ι).1 ?_,
    Subfunctor.lift_ι _ _⟩
  · rintro m - ⟨z, rfl⟩ k
    have hv : (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m.unop k).op z ∈
        (Λ[n + 2, i]).obj (op ⦋0⦌) := by
      rw [horn_obj_zero]
      trivial
    have e : Y.map (SimplexCategory.const ⦋0⦌ m.unop k).op (l.app m z) =
        (Y.fullSubcomplex_o Q).ι.app _ (f.app _ ⟨_, hv⟩) :=
      (NatTrans.naturality_apply l _ z).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) ⟨_, hv⟩)
    refine (congrArg Q ?_).mpr ((f.app _ ⟨_, hv⟩).2 0)
    refine e.trans ?_
    exact ((congrArg (fun θ ↦ Y.map θ (f.app _ ⟨_, hv⟩).1)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans
        (Y.map_id_apply _ _)).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subfunctor.lift_ι _ _)).trans h)

end SSet

namespace InfinityCat

open SSet.overVertex (mapTo forget idVertex collapse)

variable {X S : SSet.{u}} {p : X ⟶ S} {x : X _⦋0⦌} (P : X _⦋0⦌ → Prop)

variable (p x) in
/-- The part of the slice over a vertex on the vertices with a property, over the slice of the
base. -/
noncomputable abbrev slicePart :
    ((overVertex x).fullSubcomplex_o fun v ↦ P ((forget x).app _ v) : SSet.{u}) ⟶
      overVertex (p.app _ x) :=
  ((overVertex x).fullSubcomplex_o fun v ↦ P ((forget x).app _ v)).ι ≫ mapTo p x

variable {P}

/-- The map of slices of an inner fibration is one, also on a part on some vertices. -/
theorem innerFibration_slicePart (hp : InnerFibration p) :
    InnerFibration (slicePart p x P) := by
  have hlift : ∀ {n : ℕ} {i : Fin (n + 3)}, 0 < i → i < Fin.last (n + 2) →
      HasLiftingProperty Λ[n + 2, i].ι p := fun h₀ h₁ ↦
    hp.mem _ (horn_ι_mem_innerHornInclusions h₀ h₁)
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h₀, h₁⟩
  rename_i n
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨l, hl, hlg⟩ := SSet.overVertex.exists_lift_horn_mapTo
    (f ≫ (Subcomplex.ι _)) g ((Category.assoc _ _ _).trans sq.w)
    (fun t ht ↦ by
      have := hlift h₀ h₁
      have sq' : CommSq _ Λ[n + 2, i].ι p t := ⟨ht⟩
      exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩)
    (fun s σ₀ τ _ _ hw ↦ by
      have := hlift (i := i.castSucc) (Fin.castSucc_pos_iff.2 h₀) (Fin.castSucc_lt_last i)
      have sq' : CommSq σ₀ Λ[n + 3, i.castSucc].ι p τ := ⟨hw⟩
      exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩)
  obtain ⟨l', hl₁, hl₂⟩ := SSet.exists_lift_fullSubcomplex f l hl
  exact ⟨⟨⟨l', hl₁, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl₂).trans hlg)⟩⟩⟩

/-- An edge of the slice over a coCartesian edge is coCartesian. -/
theorem isCoCartesianEdge_slicePart
    {e : ((overVertex x).fullSubcomplex_o fun v ↦ P ((forget x).app _ v) : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge p ((forget x).app _ e.1)) :
    IsCoCartesianEdge (slicePart p x P) e := by
  intro n f g w hd
  have hfd : ((f ≫ Subcomplex.ι _) ≫ forget x).app _ (hornInitialEdge n) =
      (forget x).app _ e.1 := by rw [← hd]; rfl
  obtain ⟨l, hl, hlg⟩ := SSet.overVertex.exists_lift_horn_mapTo
    (f ≫ (Subcomplex.ι _)) g ((Category.assoc _ _ _).trans w)
    (fun t ht ↦ he n _ t ht hfd)
    (fun s σ₀ τ hs hσ hw ↦ he (n + 1) σ₀ τ hw (by
      rw [← hfd, ← hs, ← hσ]
      refine congrArg (σ₀.app _) (Subtype.ext ?_)
      refine SSet.stdSimplex.ext _ _ fun k ↦ ?_
      show _ = (Fin.last _).succAbove _
      rw [Fin.succAbove_last]
      fin_cases k <;> rfl))
  obtain ⟨l', hl₁, hl₂⟩ := SSet.exists_lift_fullSubcomplex f l hl
  exact ⟨l', hl₁, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl₂).trans hlg)⟩

/-- The map of slices of a coCartesian fibration is one, also on a part on vertices with a
property that some coCartesian lifts keep. -/
theorem isCoCartesianFibration_slicePart (hp : IsCoCartesianFibration p)
    (hP : ∀ (v : X _⦋0⦌) (f : S _⦋1⦌), S.δ 1 f = p.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ p.app _ e = f ∧ IsCoCartesianEdge p e ∧ P (X.δ 0 e)) :
    IsCoCartesianFibration (slicePart p x P) := by
  refine ⟨innerFibration_slicePart hp.1, fun v φ hφ ↦ ?_⟩
  obtain ⟨e, he₁, he₂, he, heP⟩ := hP ((forget x).app _ v.1) ((forget _).app _ φ)
    (((δ_naturality_apply (forget (p.app _ x)) (1 : Fin 2) φ).symm.trans
      (congrArg ((forget _).app _) hφ)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.overVertex.mapTo_forget p x) _) v.1))
    ((congrArg (fun a ↦ P ((forget x).app _ a)) ((congrArg (fun θ ↦ (overVertex x).map θ v.1)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans
        ((overVertex x).map_id_apply _ _))).mp (v.2 0))
  let F : ∀ j : Fin 3, j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ X) := fun j _ ↦
    if j = 1 then yonedaEquiv.symm v.1.1 else yonedaEquiv.symm e
  have hv : X.δ 1 v.1.1 = X.δ 1 e := by
    rw [he₁, SSet.overVertex.forget_app_eq_δ]
    rfl
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by
      fin_cases j <;> fin_cases k <;> simp_all
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    simp only [F, if_pos, if_neg (by decide : (2 : Fin 3) ≠ 1), Equiv.apply_symm_apply]
    exact hv
  have hw : hF.desc ≫ p = Λ[2, 0].ι ≫ yonedaEquiv.symm φ.1 := by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, hF.ι_desc, ← Category.assoc, horn.ι_ι]
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    obtain rfl | rfl : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
    · simp only [F, if_pos, Equiv.apply_symm_apply]
      refine (congrArg Subtype.val hφ).symm.trans ?_
      exact (SSet.overVertex.δ_val (1 : Fin 2) φ).trans rfl
    · simp only [F, if_neg (by decide : (2 : Fin 3) ≠ 1), Equiv.apply_symm_apply]
      exact he₂.trans (SSet.overVertex.forget_app_eq_δ φ)
  obtain ⟨σ, hσ₀, hσ⟩ := he 0 hF.desc (yonedaEquiv.symm φ.1) hw (by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hF.ι_desc 2 (by decide)) (op ⦋1⦌))
      (stdSimplex.objEquiv.symm (𝟙 _))
    simp only [F, if_neg (by decide : (2 : Fin 3) ≠ 1)] at h
    refine Eq.trans ?_ (h.trans (X.map_id_apply _ e))
    refine congrArg (hF.desc.app _) (Subtype.ext ?_)
    refine SSet.stdSimplex.ext _ _ fun k ↦ ?_
    fin_cases k <;> rfl)
  let t := yonedaEquiv σ
  have ht : ∀ j hj, X.δ j t = yonedaEquiv (F j hj) := fun j hj ↦ by
    rw [← hF.ι_desc j hj, ← hσ₀, ← Category.assoc, horn.ι_ι]
    exact (stdSimplex.yonedaEquiv_δ_comp σ j).symm
  have ht₁ : X.δ 1 t = v.1.1 := (ht 1 (by decide)).trans (Equiv.apply_symm_apply _ _)
  have ht₂ : X.δ 2 t = e := (ht 2 (by decide)).trans (Equiv.apply_symm_apply _ _)
  let w : (overVertex x) _⦋1⦌ := ⟨t, by
    rw [show SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last _) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _) ≫ SimplexCategory.δ 1 by
      ext k : 3; rfl, op_comp, Functor.map_comp_apply]
    exact (congrArg _ ht₁).trans v.1.2⟩
  have hwf : (forget x).app _ w = e :=
    (SSet.overVertex.forget_app_eq_δ w).trans ht₂
  have hvert : ∀ k : Fin 2,
      P ((forget x).app _ ((overVertex x).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op w)) := by
    intro k
    rw [NatTrans.naturality_apply (forget x), hwf]
    have h₁ : P (X.δ 1 e) := by
      rw [he₁]
      refine (congrArg P ?_).mp (v.2 0)
      exact congrArg ((forget x).app _) ((congrArg (fun θ ↦ (overVertex x).map θ v.1)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans
          ((overVertex x).map_id_apply _ _))
    fin_cases k
    · refine (congrArg P ?_).mp h₁
      exact congrArg (fun θ ↦ X.map θ e) (Quiver.Hom.unop_inj (by ext l : 3; fin_cases l; rfl))
    · refine (congrArg P ?_).mp heP
      exact congrArg (fun θ ↦ X.map θ e) (Quiver.Hom.unop_inj (by ext l : 3; fin_cases l; rfl))
  refine ⟨⟨w, hvert⟩, Subtype.ext (Subtype.ext ?_), Subtype.ext ?_,
    isCoCartesianEdge_slicePart (by rw [hwf]; exact he)⟩
  · exact (SSet.overVertex.δ_val (1 : Fin 2) w).trans ht₁
  · exact (yonedaEquiv_comp σ p).symm.trans
      ((congrArg yonedaEquiv hσ).trans (Equiv.apply_symm_apply _ _))

/-- The contraction of a slice fixes the identity of the vertex. -/
theorem collapse_degenerate_idVertex {s : S _⦋0⦌} {m : SimplexCategoryᵒᵖ}
    (e : (Δ[1] : SSet.{u}).obj m) :
    (collapse s).app m ((overVertex s).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (idVertex s),
        e) =
      (overVertex s).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (idVertex s) := by
  refine Subtype.ext ?_
  show S.map _ (S.map _ (S.map _ s)) = S.map _ (S.map _ s)
  simp only [← S.map_comp_apply]
  exact congrArg (fun θ ↦ S.map θ s)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- In the part of the slice over a vertex of a coCartesian fibration on vertices with a property
that some coCartesian lifts keep, the simplices over the identity of the image of the vertex are
right anodyne. -/
theorem rightAnodyne_fibre_slicePart (hp : IsCoCartesianFibration p)
    (hσ : ∀ v : X _⦋0⦌, IsCoCartesianEdge p (X.σ 0 v))
    (hP : ∀ (v : X _⦋0⦌) (f : S _⦋1⦌), S.δ 1 f = p.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ p.app _ e = f ∧ IsCoCartesianEdge p e ∧ P (X.δ 0 e)) :
    rightAnodyne (fibre (slicePart p x P) (idVertex (p.app _ x))).ι := by
  let W := (overVertex x).fullSubcomplex_o fun v ↦ P ((forget x).app _ v)
  let A := fibre (slicePart p x P) (idVertex (p.app _ x))
  let H₀ : (W : SSet.{u}) ⊗ Δ[1] ⟶ overVertex (p.app _ x) :=
    slicePart p x P ▷ Δ[1] ≫ collapse (p.app _ x)
  have hA : ∀ {m : SimplexCategoryᵒᵖ} (z : (A : SSet.{u}).obj m),
      (slicePart p x P).app m z.1 =
        (overVertex _).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (idVertex (p.app _ x)) := by
    rintro m ⟨z, hz⟩
    obtain ⟨θ, hθ⟩ := Subcomplex.mem_ofSimplex_obj_iff _ _ |>.1 hz
    exact hθ.symm.trans (congrArg (fun k ↦ (overVertex (p.app _ x)).map k _)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))
  obtain ⟨G, hG, hG₁, hG₀, -⟩ :=
    (isCoCartesianFibration_slicePart hp hP).exists_coCartesian_homotopy_of_mono
      A.ι (𝟙 _) H₀ (fst _ _ ≫ A.ι) (by
        rw [Category.id_comp, ι₀_comp_assoc]
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
        show S.map _ ((slicePart p x P).app m z).1 = ((slicePart p x P).app m z).1
        refine (congrArg (fun θ ↦ S.map (Quiver.Hom.op θ) _) ?_).trans (S.map_id_apply _ _)
        ext k : 3
        induction k using Fin.lastCases with
        | last => exact SSet.overVertex.collapseExtend_last _
        | cast k =>
          show (SSet.overVertex.collapseExtend _).toOrderHom k.castSucc = k.castSucc
          rw [SSet.overVertex.collapseExtend_castSucc]
          exact if_pos rfl)
      (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, e⟩ ↦ by
        show (slicePart p x P).app m z.1 = (collapse _).app m ((slicePart p x P).app m z.1, e)
        rw [hA z, collapse_degenerate_idVertex])
      (by rw [← Category.assoc, ι₀_fst, Category.id_comp, Category.comp_id])
      (fun k ↦ by
        refine (congrArg (IsCoCartesianEdge _) ?_).mp
          (isCoCartesianEdge_slicePart (e := (W : SSet.{u}).σ 0 k.1) (by
            refine (congrArg (IsCoCartesianEdge p) ?_).mp (hσ ((forget x).app _ k.1.1))
            exact (σ_naturality_apply (forget x) (0 : Fin 1) k.1.1).symm))
        rw [lift_fst_assoc, yonedaEquiv_comp]
        exact congrArg (A.ι.app _)
          (congrArg (fun θ ↦ (A : SSet.{u}).map θ k)
            (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))))
  refine SSet.rightAnodyne_of_deformation A G hG₀ fun m ⟨z, e⟩ hz ↦ ?_
  let y : ((W : SSet.{u}) ⊗ Δ[1]).obj m := (z, e)
  rcases hz with ⟨-, he⟩ | ⟨hz, -⟩
  · refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const m.unop ⦋0⦌ 0, ?_⟩
    refine Eq.trans ?_ (congrArg (fun k ↦ k.app m y) hG).symm
    refine (SSet.overVertex.collapse_app_one (p.app _ x) ((slicePart p x P).app m z) e
      fun k ↦ ?_).symm
    exact (mem_horn_one_iff (Fin.last 1) 0 (by decide) e).1 he k
  · exact (congrArg (· ∈ A.obj m)
      (congrArg (fun k ↦ k.app m
        (((⟨z, hz⟩ : (A : SSet.{u}).obj m), e) : ((A : SSet.{u}) ⊗ Δ[1]).obj m)) hG₁).symm).mp hz

end InfinityCat
