import Canon.HigherCat.PicardCompletion.Witnesses.GrouplikeGamma

/-!
# Sums in a grouplike special Γ-space

In a special `Γ`-space whose values are Kan complexes, maps into `F⟨m⟩` are determined up to
homotopy by their `m` components, and `F⟨m + 1⟩` splits as `F⟨m⟩ × F⟨1⟩`. When the Γ-space is
grouplike, adding a function of one coordinate to another coordinate is a weak equivalence.

## Main definitions

* `CobordismProgram.Segal.IsGrouplikeSpecial`: the Segal maps are weak equivalences and every
  point of the value at `⟨1⟩` has an inverse up to a path.
* `CobordismProgram.Segal.dropLast`: the projection of `⟨m + 1⟩` onto `⟨m⟩`.

## Main results

* `CobordismProgram.Segal.isWeakEquivalence_split`: the splitting of the last coordinate.
* `CobordismProgram.Segal.IsGrouplikeSpecial.isWeakEquivalence_lift_fold`: if a pair of maps
  `d`, `e` is a weak equivalence, so is the pair of `d` and the sum of `e` and a function of `d`.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.SegalGamma TensorCat

namespace CobordismProgram.Segal

/-- A Γ-space is grouplike special when its Segal maps are weak equivalences and every point of
its value at `⟨1⟩` has an inverse up to a path. -/
structure IsGrouplikeSpecial (A : SegalGamma ⥤ SSet.{0}) : Prop where
  segal : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m => A.map (segalMorphism m β))
  inverse : ∀ x : (A.obj (1 : ℕ)) _⦋0⦌, ∃ (q : (A.obj (2 : ℕ)) _⦋0⦌)
    (e : (A.obj (0 : ℕ)) _⦋0⦌),
      SSet.π₀.mk ((A.map (segalMorphism 2 0)).app _ q) = SSet.π₀.mk x ∧
        SSet.π₀.mk ((A.map foldMorphism).app _ q) =
          SSet.π₀.mk ((A.map unitMorphism).app _ e)

section

variable {F : SegalGamma ⥤ SSet.{0}} [∀ m, SSet.KanComplex (F.obj m)] {K : SSet.{0}}

/-- Maps into `F⟨m⟩` with homotopic components are homotopic. -/
theorem mk_ext {m : ℕ}
    (hm : IsWeakEquivalence (Pi.lift fun β : Fin m => F.map (segalMorphism m β)))
    {f g : K ⟶ F.obj m}
    (h : ∀ β : Fin m, HomotopyClass.mk (f ≫ F.map (segalMorphism m β)) =
      HomotopyClass.mk (g ≫ F.map (segalMorphism m β))) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  have := kanComplex_pi fun _ : Fin m => F.obj (1 : ℕ)
  have key : ∀ k : K ⟶ F.obj m, k ≫ (Pi.lift fun β : Fin m => F.map (segalMorphism m β)) =
      (Pi.lift fun _ : Fin m => 𝟙 K) ≫ Limits.Pi.map fun β => k ≫ F.map (segalMorphism m β) :=
    fun k => Limits.Pi.hom_ext _ _ fun β => by simp
  refine hm.mk_eq_of_comp_eq ?_
  rw [key f, key g]
  exact HomotopyClass.mk_comp_congr_right _ (HomotopyClass.mk_pi_map_congr h)

/-- There is a map into `F⟨m⟩` with prescribed components up to homotopy. -/
theorem exists_hom {m : ℕ}
    (hm : IsWeakEquivalence (Pi.lift fun β : Fin m => F.map (segalMorphism m β)))
    (f : Fin m → (K ⟶ F.obj (1 : ℕ))) :
    ∃ k : K ⟶ F.obj m, ∀ β : Fin m,
      HomotopyClass.mk (k ≫ F.map (segalMorphism m β)) = HomotopyClass.mk (f β) := by
  have := kanComplex_pi fun _ : Fin m => F.obj (1 : ℕ)
  obtain ⟨s, -, hs⟩ := hm.exists_homotopyInverse
  exact ⟨Pi.lift f ≫ s, fun β => by
    simpa using HomotopyClass.mk_comp_congr_left
      (HomotopyClass.mk_comp_congr_right (Pi.lift f) hs) (Pi.π _ β)⟩

/-- The projection of `⟨m + 1⟩` onto `⟨m⟩` that sends the last element to the base point. -/
def dropLast (m : ℕ) : @Quiver.Hom SegalGamma _ (m + 1 : ℕ) m :=
  ofFun (Fin.snoc (α := fun _ => Fin (m + 1)) Fin.succ 0)

/-- The components of the projection. -/
theorem dropLast_comp_segalMorphism (m : ℕ) (β : Fin m) :
    dropLast m ≫ segalMorphism m β = segalMorphism (m + 1) β.castSucc := by
  refine SegalGamma.hom_ext fun j => ?_
  rw [comp_toFun]
  induction j using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      change (segalMorphism m β).hom.toFun (Fin.snoc (α := fun _ => Fin (m + 1)) Fin.succ 0
        (Fin.last m)) = _
      rw [Fin.snoc_last]
      refine (segalMorphism m β).hom.map_point.trans (if_neg ?_).symm
      simp only [Fin.val_succ, Fin.val_last, Fin.val_castSucc]
      omega
    | cast i => simp [dropLast, segalMorphism, ofFun]

/-- `F⟨m + 1⟩` splits off its last coordinate. -/
theorem isWeakEquivalence_split
    (hF : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m => F.map (segalMorphism m β)))
    (m : ℕ) :
    IsWeakEquivalence
      (lift (F.map (dropLast m)) (F.map (segalMorphism (m + 1) (Fin.last m)))) := by
  obtain ⟨g, hg⟩ := exists_hom (hF (m + 1)) (K := F.obj m ⊗ F.obj (1 : ℕ))
    (Fin.snoc (α := fun _ => F.obj m ⊗ F.obj (1 : ℕ) ⟶ F.obj (1 : ℕ))
      (fun β => fst _ _ ≫ F.map (segalMorphism m β)) (snd _ _))
  refine isWeakEquivalence_of_homotopyInverse _ g (mk_ext (hF (m + 1)) fun β => ?_) ?_
  · rw [Category.assoc, HomotopyClass.mk_comp_congr_right _ (hg β)]
    induction β using Fin.lastCases with
    | last => simp
    | cast β => simp [← Functor.map_comp, dropLast_comp_segalMorphism]
  · have h₁ : HomotopyClass.mk (g ≫ F.map (dropLast m)) = HomotopyClass.mk (fst _ _) :=
      mk_ext (hF m) fun β => by
        rw [Category.assoc, ← Functor.map_comp, dropLast_comp_segalMorphism, hg]
        simp
    rw [comp_lift, HomotopyClass.mk_lift_congr h₁ (hg (Fin.last m))]
    simp

variable {X B : SSet.{0}}

/-- Adding a function of one coordinate to another coordinate is a weak equivalence: if the pair
of `d` and `e` is a weak equivalence and `v` is a pair of `d ≫ c` and `e` up to homotopy, then the
pair of `d` and the sum of `v` is a weak equivalence. -/
theorem IsGrouplikeSpecial.isWeakEquivalence_lift_fold (hF : IsGrouplikeSpecial F) (d : X ⟶ B)
    (e : X ⟶ F.obj (1 : ℕ)) (c : B ⟶ F.obj (1 : ℕ)) (v : X ⟶ F.obj (2 : ℕ))
    (hde : IsWeakEquivalence (lift d e))
    (h₀ : HomotopyClass.mk (v ≫ F.map (segalMorphism 2 0)) = HomotopyClass.mk (d ≫ c))
    (h₁ : HomotopyClass.mk (v ≫ F.map (segalMorphism 2 1)) = HomotopyClass.mk e) :
    IsWeakEquivalence (lift d (v ≫ F.map foldMorphism)) := by
  have := kanComplex_tensor (F.obj (1 : ℕ)) (F.obj (1 : ℕ))
  have two : ∀ {W : SSet.{0}} {f g : W ⟶ F.obj (2 : ℕ)},
      HomotopyClass.mk (f ≫ F.map (segalMorphism 2 0)) =
        HomotopyClass.mk (g ≫ F.map (segalMorphism 2 0)) →
      HomotopyClass.mk (f ≫ F.map (segalMorphism 2 1)) =
        HomotopyClass.mk (g ≫ F.map (segalMorphism 2 1)) →
      HomotopyClass.mk f = HomotopyClass.mk g := fun a b =>
    mk_ext (hF.segal 2) (Fin.forall_fin_two.2 ⟨a, b⟩)
  obtain ⟨h, hh⟩ := exists_hom (hF.segal 2)
    ![fst (F.obj (1 : ℕ)) (F.obj (1 : ℕ)), snd (F.obj (1 : ℕ)) (F.obj (1 : ℕ))]
  let p : F.obj (2 : ℕ) ⟶ F.obj (1 : ℕ) ⊗ F.obj (1 : ℕ) :=
    lift (F.map (segalMorphism 2 0)) (F.map (segalMorphism 2 1))
  have hhp : HomotopyClass.mk (h ≫ p) = HomotopyClass.mk (𝟙 _) := by
    rw [comp_lift, HomotopyClass.mk_lift_congr (hh 0) (hh 1)]
    simp
  have hph : HomotopyClass.mk (p ≫ h) = HomotopyClass.mk (𝟙 _) :=
    two (by simpa [p] using HomotopyClass.mk_comp_congr_right p (hh 0))
      (by simpa [p] using HomotopyClass.mk_comp_congr_right p (hh 1))
  have hφ : IsWeakEquivalence (h ≫ gammaShear F) :=
    (isWeakEquivalence_of_homotopyInverse h p hhp hph).comp
      (isWeakEquivalence_shear (fun m => inferInstance) hF.segal hF.inverse)
  obtain ⟨ψ, hψ, hψ'⟩ := hφ.exists_homotopyInverse
  let μ : F.obj (1 : ℕ) ⊗ F.obj (1 : ℕ) ⟶ F.obj (1 : ℕ) := h ≫ F.map foldMorphism
  have hφ' : HomotopyClass.mk (h ≫ gammaShear F) = HomotopyClass.mk (lift (fst _ _) μ) := by
    rw [gammaShear, comp_lift]
    exact HomotopyClass.mk_lift_congr (hh 0) rfl
  have hψ₀ : HomotopyClass.mk (ψ ≫ fst _ _) = HomotopyClass.mk (fst _ _) := by
    have a := HomotopyClass.mk_comp_congr_left
      (HomotopyClass.mk_comp_congr_right ψ hφ') (fst _ _)
    have b := HomotopyClass.mk_comp_congr_left hψ' (fst _ _)
    simp only [Category.assoc, lift_fst, Category.id_comp] at a b
    exact a.symm.trans b
  have hμψ : HomotopyClass.mk (lift (fst _ _) μ ≫ ψ ≫ snd _ _) = HomotopyClass.mk (snd _ _) := by
    refine (HomotopyClass.mk_comp_congr_left hφ'.symm _).trans ?_
    simpa using HomotopyClass.mk_comp_congr_left hψ (snd _ _)
  have hψμ : HomotopyClass.mk (lift (fst _ _) (ψ ≫ snd _ _) ≫ μ) =
      HomotopyClass.mk (snd _ _) := by
    have a : HomotopyClass.mk ψ = HomotopyClass.mk (lift (fst _ _) (ψ ≫ snd _ _)) := by
      refine Eq.trans ?_ (HomotopyClass.mk_lift_congr hψ₀ rfl)
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    refine (HomotopyClass.mk_comp_congr_left a.symm μ).trans ?_
    have b := HomotopyClass.mk_comp_congr_left hψ' (snd _ _)
    simpa [gammaShear, μ] using b
  -- the transformation of `B × F⟨1⟩` adding `c`
  let Φ : B ⊗ F.obj (1 : ℕ) ⟶ B ⊗ F.obj (1 : ℕ) :=
    lift (fst _ _) ((c ▷ F.obj (1 : ℕ)) ≫ μ)
  have hΦ : IsWeakEquivalence Φ := by
    refine isWeakEquivalence_of_homotopyInverse _
      (lift (fst _ _) ((c ▷ F.obj (1 : ℕ)) ≫ ψ ≫ snd _ _)) ?_ ?_
    · have e' : Φ ≫ (c ▷ F.obj (1 : ℕ)) ≫ ψ ≫ snd _ _ =
          (c ▷ F.obj (1 : ℕ)) ≫ lift (fst _ _) μ ≫ ψ ≫ snd _ _ := by
        simp only [Φ, ← Category.assoc]
        congr 2
      rw [comp_lift, lift_fst, e']
      refine (HomotopyClass.mk_lift_congr rfl
        (HomotopyClass.mk_comp_congr_right (c ▷ F.obj (1 : ℕ)) hμψ)).trans ?_
      simp
    · have e' : lift (fst _ _) ((c ▷ F.obj (1 : ℕ)) ≫ ψ ≫ snd _ _) ≫ (c ▷ F.obj (1 : ℕ)) ≫ μ =
          (c ▷ F.obj (1 : ℕ)) ≫ lift (fst _ _) (ψ ≫ snd _ _) ≫ μ := by
        simp only [← Category.assoc]
        congr 1
      rw [comp_lift, lift_fst, e']
      refine (HomotopyClass.mk_lift_congr rfl
        (HomotopyClass.mk_comp_congr_right (c ▷ F.obj (1 : ℕ)) hψμ)).trans ?_
      simp
  have hv : HomotopyClass.mk v = HomotopyClass.mk (lift (d ≫ c) e ≫ h) :=
    two (by simpa [h₀] using (HomotopyClass.mk_comp_congr_right (lift (d ≫ c) e) (hh 0)).symm)
      (by simpa [h₁] using (HomotopyClass.mk_comp_congr_right (lift (d ≫ c) e) (hh 1)).symm)
  refine (hde.comp hΦ).of_homotopyClass_eq ?_
  rw [comp_lift, lift_fst]
  refine HomotopyClass.mk_lift_congr rfl (Eq.trans ?_ (HomotopyClass.mk_comp_congr_left hv _).symm)
  simp [μ]

end

end CobordismProgram.Segal
