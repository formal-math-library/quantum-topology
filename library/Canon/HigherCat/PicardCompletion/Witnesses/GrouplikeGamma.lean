import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.GammaSmashSegal
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.TensorCat.TC.Presentation

/-!
# The shear map of a grouplike Γ-space

For a special `Γ`-space `Q` with Kan complexes as values in which every point of `Q⟨1⟩` has an
inverse up to a path, the map `Q⟨2⟩ ⟶ Q⟨1⟩ × Q⟨1⟩` given by the first Segal morphism and the fold
map is a weak homotopy equivalence: translation by a point has translation by an inverse as an
inverse up to homotopy, by associativity. The same then holds at every `⟨j⟩`.

## Main results

* `HigherCat.isWeakEquivalence_shear`: the shear map at `⟨1⟩`.
* `HigherCat.IsSymmetricMonoidal.isWeakEquivalence_shear_app`: the shear map at `⟨j⟩`, in a
  multi-index at which every point is invertible.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

section HomotopyClass

variable {X Y Z W : SSet.{u}}

/-- Pairing with a fixed map preserves homotopy. -/
noncomputable def homotopyLiftLeft {f f' : X ⟶ Y} (H : SSet.Homotopy f f') (g : X ⟶ Z) :
    SSet.Homotopy (lift f g) (lift f' g) where
  h := lift H.h (fst _ _ ≫ g)
  h₀ := by ext : 1 <;> simp
  h₁ := by ext : 1 <;> simp
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩ <;> simp at hx

/-- The homotopy class of a pairing depends on the classes of the components alone. -/
theorem HomotopyClass.mk_lift_congr {f f' : X ⟶ Y} {g g' : X ⟶ Z}
    (hf : HomotopyClass.mk f = HomotopyClass.mk f')
    (hg : HomotopyClass.mk g = HomotopyClass.mk g') :
    HomotopyClass.mk (lift f g) = HomotopyClass.mk (lift f' g') := by
  have key : ∀ {Y' Z' : SSet.{u}} {a a' : X ⟶ Y'} (b : X ⟶ Z'),
      HomotopyClass.mk a = HomotopyClass.mk a' →
      HomotopyClass.mk (lift a b) = HomotopyClass.mk (lift a' b) := by
    intro Y' Z' a a' b h
    exact congrArg (Quot.lift (fun p : X ⟶ Y' => HomotopyClass.mk (lift p b))
      fun _ _ ⟨H⟩ => HomotopyClass.mk_eq_of_homotopy (homotopyLiftLeft H b)) h
  refine (key g hf).trans ?_
  have h := HomotopyClass.mk_comp_congr_left (key f' hg) (lift (snd Z Y) (fst Z Y))
  simpa [comp_lift] using h

/-- Maps into a Kan complex are determined up to homotopy by their composites with a weak
homotopy equivalence between Kan complexes. -/
theorem IsWeakEquivalence.mk_eq_of_comp_eq [SSet.KanComplex Y] [SSet.KanComplex Z] {s : Y ⟶ Z}
    (hs : IsWeakEquivalence s) {f g : X ⟶ Y}
    (h : HomotopyClass.mk (f ≫ s) = HomotopyClass.mk (g ≫ s)) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  obtain ⟨t, ht, -⟩ := hs.exists_homotopyInverse
  have h' := HomotopyClass.mk_comp_congr_left h t
  have hf := HomotopyClass.mk_comp_congr_right f ht
  have hg := HomotopyClass.mk_comp_congr_right g ht
  simp only [Category.assoc, Category.comp_id] at h' hf hg
  exact hf.symm.trans (h'.trans hg)

/-- Points in the same path component give homotopic constant maps. -/
theorem HomotopyClass.mk_const_congr {x y : Y _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    HomotopyClass.mk (SSet.const x : X ⟶ Y) = HomotopyClass.mk (SSet.const y) := by
  have key : ∀ a b : Y _⦋0⦌, Nonempty (SSet.Edge a b) →
      HomotopyClass.mk (SSet.const a : X ⟶ Y) = HomotopyClass.mk (SSet.const b) := fun a b
        hab => by
    obtain ⟨ed⟩ := hab
    exact HomotopyClass.mk_eq_of_homotopy
      { h := snd X Δ[1] ≫ SSet.yonedaEquiv.symm ed.edge
        h₀ := by
          rw [SSet.ι₀_snd_assoc, SSet.const_comp]
          refine congrArg SSet.const ?_
          simpa [intervalVertex] using ConcreteCategory.congr_hom
            (congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Y => f.app (op ⦋0⦌))
              (intervalVertex_zero_comp_edge ed))
            (SSet.stdSimplex.obj₀Equiv.symm 0)
        h₁ := by
          rw [SSet.ι₁_snd_assoc, SSet.const_comp]
          refine congrArg SSet.const ?_
          simpa [intervalVertex] using ConcreteCategory.congr_hom
            (congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Y => f.app (op ⦋0⦌))
              (intervalVertex_one_comp_edge ed))
            (SSet.stdSimplex.obj₀Equiv.symm 0)
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  exact ((SSet.π₀.mk_eq_mk_iff ..).1 h).rec key (fun _ => rfl) (fun _ _ _ e => e.symm)
    (fun _ _ _ _ _ e e' => e.trans e')

end HomotopyClass

open SegalGamma TensorCat

section Shear

variable (Q : SegalGamma ⥤ SSet.{u})

/-- The shear map `Q⟨2⟩ ⟶ Q⟨1⟩ × Q⟨1⟩`: the first Segal morphism and the fold map. -/
def gammaShear : Q.obj (2 : ℕ) ⟶ Q.obj (1 : ℕ) ⊗ Q.obj (1 : ℕ) :=
  lift (Q.map (segalMorphism 2 0)) (Q.map foldMorphism)

variable {Q}

/-- In a special `Γ`-space of Kan complexes in which every point of `Q⟨1⟩` has an inverse up to
a path, the shear map is a weak homotopy equivalence. -/
theorem isWeakEquivalence_shear (hK : ∀ m, SSet.KanComplex (Q.obj m))
    (hseg : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m => Q.map (segalMorphism m β)))
    (hinv : ∀ x : (Q.obj (1 : ℕ)) _⦋0⦌, ∃ (q : (Q.obj (2 : ℕ)) _⦋0⦌)
      (e : (Q.obj (0 : ℕ)) _⦋0⦌),
      SSet.π₀.mk ((Q.map (segalMorphism 2 0)).app _ q) = SSet.π₀.mk x ∧
        SSet.π₀.mk ((Q.map foldMorphism).app _ q) =
          SSet.π₀.mk ((Q.map unitMorphism).app _ e)) :
    IsWeakEquivalence (gammaShear Q) := by
  have := hK
  let s : Q.obj (2 : ℕ) ⟶ (Q.obj (1 : ℕ)) ⊗ (Q.obj (1 : ℕ)) :=
    lift (Q.map (segalMorphism 2 0)) (Q.map (segalMorphism 2 1))
  have := kanComplex_tensor (Q.obj (1 : ℕ)) (Q.obj (1 : ℕ))
  have hs : IsWeakEquivalence s := by
    have e : s = Pi.lift (fun β : Fin 2 => Q.map (segalMorphism 2 β)) ≫
        lift (Pi.π (fun _ : Fin 2 => (Q.obj (1 : ℕ))) 0) (Pi.π (fun _ : Fin 2 => (Q.obj (1 : ℕ)))
          1) := by
      simp [s, comp_lift]
    have hiso : IsIso (lift (Pi.π (fun _ : Fin 2 => (Q.obj (1 : ℕ))) 0) (Pi.π (fun _ : Fin 2 =>
      (Q.obj (1 : ℕ))) 1)) :=
      by
      refine ⟨Pi.lift ![fst _ _, snd _ _], ?_, ?_⟩
      · refine Limits.Pi.hom_ext _ _ fun i => ?_
        fin_cases i <;> simp
      · ext : 1 <;> simp [comp_lift]
    rw [e]
    exact (hseg 2).comp (isWeakEquivalence_of_isIso _)
  obtain ⟨h, hsh, hhs⟩ := hs.exists_homotopyInverse
  -- a map into `Q⟨2⟩` is determined by its two components, and has any two given ones
  have two : ∀ {W : SSet.{u}} {f g : W ⟶ Q.obj (2 : ℕ)},
      HomotopyClass.mk (f ≫ Q.map (segalMorphism 2 0)) =
        HomotopyClass.mk (g ≫ Q.map (segalMorphism 2 0)) →
      HomotopyClass.mk (f ≫ Q.map (segalMorphism 2 1)) =
        HomotopyClass.mk (g ≫ Q.map (segalMorphism 2 1)) →
      HomotopyClass.mk f = HomotopyClass.mk g := fun h₀ h₁ => hs.mk_eq_of_comp_eq (by
        simpa [s, comp_lift] using HomotopyClass.mk_lift_congr h₀ h₁)
  have comps : ∀ {W : SSet.{u}} (f g : W ⟶ (Q.obj (1 : ℕ))),
      HomotopyClass.mk ((lift f g ≫ h) ≫ Q.map (segalMorphism 2 0)) = HomotopyClass.mk f ∧
        HomotopyClass.mk ((lift f g ≫ h) ≫ Q.map (segalMorphism 2 1)) = HomotopyClass.mk g := by
    intro W f g
    have e := HomotopyClass.mk_comp_congr_right (lift f g) hhs
    have e0 := HomotopyClass.mk_comp_congr_left e (fst (Q.obj (1 : ℕ)) (Q.obj (1 : ℕ)))
    have e1 := HomotopyClass.mk_comp_congr_left e (snd (Q.obj (1 : ℕ)) (Q.obj (1 : ℕ)))
    simp only [s, Category.assoc, lift_fst, lift_snd, Category.comp_id] at e0 e1
    exact ⟨by simpa using e0, by simpa using e1⟩
  let μ : (Q.obj (1 : ℕ)) ⊗ (Q.obj (1 : ℕ)) ⟶ (Q.obj (1 : ℕ)) := h ≫ Q.map foldMorphism
  let L : (Q.obj (1 : ℕ)) _⦋0⦌ → ((Q.obj (1 : ℕ)) ⟶ (Q.obj (1 : ℕ))) := fun x => lift (SSet.const
    x) (𝟙 (Q.obj (1 : ℕ))) ≫ μ
  have := kanComplex_pi fun _ : Fin 0 => (Q.obj (1 : ℕ))
  have := kanComplex_pi fun _ : Fin 3 => (Q.obj (1 : ℕ))
  -- translations by points whose product is the unit compose to the identity
  have key : ∀ (x x' : (Q.obj (1 : ℕ)) _⦋0⦌) (q : (Q.obj (2 : ℕ)) _⦋0⦌) (e : (Q.obj (0 : ℕ)) _⦋0⦌),
      SSet.π₀.mk ((Q.map (segalMorphism 2 0)).app _ q) = SSet.π₀.mk x' →
      SSet.π₀.mk ((Q.map (segalMorphism 2 1)).app _ q) = SSet.π₀.mk x →
      SSet.π₀.mk ((Q.map foldMorphism).app _ q) = SSet.π₀.mk ((Q.map unitMorphism).app _ e) →
      HomotopyClass.mk (L x ≫ L x') = HomotopyClass.mk (𝟙 (Q.obj (1 : ℕ))) := by
    intro x x' q e hq₀ hq₁ hqμ
    obtain ⟨h₃, -, hh₃⟩ := (hseg 3).exists_homotopyInverse
    let T : (Q.obj (1 : ℕ)) ⟶ Q.obj (3 : ℕ) :=
      Pi.lift ![SSet.const x', SSet.const x, 𝟙 (Q.obj (1 : ℕ))] ≫ h₃
    have hT : ∀ i : Fin 3, HomotopyClass.mk (T ≫ Q.map (segalMorphism 3 i)) =
        HomotopyClass.mk (![SSet.const x', SSet.const x, 𝟙 (Q.obj (1 : ℕ))] i) := by
      intro i
      have h' := HomotopyClass.mk_comp_congr_left
        (HomotopyClass.mk_comp_congr_right (Pi.lift ![SSet.const x', SSet.const x, 𝟙 (Q.obj (1 :
          ℕ))]) hh₃)
        (Pi.π (fun _ : Fin 3 => (Q.obj (1 : ℕ))) i)
      simpa [T] using h'
    let u := ofFun (m := 3) (m' := 2) ![1, 1, 2]
    let v := ofFun (m := 3) (m' := 2) ![1, 2, 2]
    let p₁₂ := ofFun (m := 3) (m' := 2) ![1, 2, 0]
    let p₂₃ := ofFun (m := 3) (m' := 2) ![0, 1, 2]
    let ι₁ := ofFun (m := 1) (m' := 2) ![2]
    let zero := ofFun (m := 1) (m' := 0) ![0]
    have u₀ : u ≫ segalMorphism 2 0 = p₁₂ ≫ foldMorphism := SegalGamma.hom_ext (by decide)
    have u₁ : u ≫ segalMorphism 2 1 = segalMorphism 3 2 := SegalGamma.hom_ext (by decide)
    have v₀ : v ≫ segalMorphism 2 0 = segalMorphism 3 0 := SegalGamma.hom_ext (by decide)
    have v₁ : v ≫ segalMorphism 2 1 = p₂₃ ≫ foldMorphism := SegalGamma.hom_ext (by decide)
    have uv : u ≫ foldMorphism = v ≫ foldMorphism := SegalGamma.hom_ext (by decide)
    have a₀ : p₁₂ ≫ segalMorphism 2 0 = segalMorphism 3 0 := SegalGamma.hom_ext (by decide)
    have a₁ : p₁₂ ≫ segalMorphism 2 1 = segalMorphism 3 1 := SegalGamma.hom_ext (by decide)
    have b₀ : p₂₃ ≫ segalMorphism 2 0 = segalMorphism 3 1 := SegalGamma.hom_ext (by decide)
    have b₁ : p₂₃ ≫ segalMorphism 2 1 = segalMorphism 3 2 := SegalGamma.hom_ext (by decide)
    have i₀ : ι₁ ≫ segalMorphism 2 0 = zero ≫ unitMorphism := SegalGamma.hom_ext (by decide)
    have i₁ : ι₁ ≫ segalMorphism 2 1 = 𝟙 _ := SegalGamma.hom_ext (by decide)
    have iμ : ι₁ ≫ foldMorphism = 𝟙 _ := SegalGamma.hom_ext (by decide)
    have hp : HomotopyClass.mk (T ≫ Q.map p₁₂) = HomotopyClass.mk (SSet.const q) := by
      refine two ?_ ?_ <;>
        simp only [Category.assoc, ← Functor.map_comp, a₀, a₁, SSet.const_comp]
      · exact (hT 0).trans (HomotopyClass.mk_const_congr hq₀.symm)
      · exact (hT 1).trans (HomotopyClass.mk_const_congr hq₁.symm)
    have hp' : HomotopyClass.mk (T ≫ Q.map p₂₃) =
        HomotopyClass.mk (lift (SSet.const x) (𝟙 (Q.obj (1 : ℕ))) ≫ h) := by
      refine two ?_ ?_
      · rw [Category.assoc, ← Functor.map_comp, b₀]
        exact (hT 1).trans (comps _ _).1.symm
      · rw [Category.assoc, ← Functor.map_comp, b₁]
        exact (hT 2).trans (comps _ _).2.symm
    have hu : HomotopyClass.mk (T ≫ Q.map u) = HomotopyClass.mk (Q.map ι₁) := by
      refine two ?_ ?_
      · rw [Category.assoc, ← Functor.map_comp, u₀, ← Functor.map_comp, i₀, Functor.map_comp,
          Functor.map_comp, ← Category.assoc]
        refine (HomotopyClass.mk_comp_congr_left hp _).trans ?_
        rw [SSet.const_comp]
        have h0 : HomotopyClass.mk (Q.map zero) = HomotopyClass.mk (SSet.const e) := by
          refine (hseg 0).mk_eq_of_comp_eq ?_
          exact congrArg _ (Limits.Pi.hom_ext _ _ fun i => i.elim0)
        refine (HomotopyClass.mk_const_congr hqμ).trans (Eq.trans ?_
          (HomotopyClass.mk_comp_congr_left h0 _).symm)
        rw [SSet.const_comp]
      · rw [Category.assoc, ← Functor.map_comp, u₁, ← Functor.map_comp, i₁, Q.map_id]
        exact hT 2
    have hv : HomotopyClass.mk (T ≫ Q.map v) =
        HomotopyClass.mk (L x ≫ lift (SSet.const x') (𝟙 (Q.obj (1 : ℕ))) ≫ h) := by
      refine two ?_ ?_
      · rw [Category.assoc, ← Functor.map_comp, v₀]
        refine (hT 0).trans (Eq.trans ?_
          (HomotopyClass.mk_comp_congr_right (L x) (comps (SSet.const x') (𝟙 _)).1.symm |>.trans
            (by simp only [Category.assoc])))
        rw [SSet.comp_const]
        rfl
      · rw [Category.assoc, ← Functor.map_comp, v₁, Functor.map_comp, ← Category.assoc]
        refine (HomotopyClass.mk_comp_congr_left hp' _).trans ?_
        refine Eq.trans ?_ ((HomotopyClass.mk_comp_congr_right (L x) (comps (SSet.const x') (𝟙
          _)).2.symm)
          |>.trans (by simp only [Category.assoc]))
        simp [L, μ]
    calc HomotopyClass.mk (L x ≫ L x')
        = HomotopyClass.mk ((L x ≫ lift (SSet.const x') (𝟙 (Q.obj (1 : ℕ))) ≫ h) ≫ Q.map
          foldMorphism) := by
          simp [L, μ]
      _ = HomotopyClass.mk ((T ≫ Q.map v) ≫ Q.map foldMorphism) :=
          (HomotopyClass.mk_comp_congr_left hv _).symm
      _ = HomotopyClass.mk ((T ≫ Q.map u) ≫ Q.map foldMorphism) := by
          rw [Category.assoc T, Category.assoc T, ← Functor.map_comp, ← Functor.map_comp, uv]
      _ = HomotopyClass.mk (Q.map ι₁ ≫ Q.map foldMorphism) :=
          HomotopyClass.mk_comp_congr_left hu _
      _ = HomotopyClass.mk (𝟙 (Q.obj (1 : ℕ))) := by rw [← Functor.map_comp, iμ, Q.map_id]
  -- hence every translation is a weak homotopy equivalence
  have hL : ∀ x, IsWeakEquivalence (L x) := by
    intro x
    obtain ⟨q, e, hx, hμ⟩ := hinv x
    let swap := ofFun (m := 2) (m' := 2) ![2, 1]
    have c₀ : swap ≫ segalMorphism 2 0 = segalMorphism 2 1 := SegalGamma.hom_ext (by decide)
    have c₁ : swap ≫ segalMorphism 2 1 = segalMorphism 2 0 := SegalGamma.hom_ext (by decide)
    have cμ : swap ≫ foldMorphism = foldMorphism := SegalGamma.hom_ext (by decide)
    have app : ∀ (f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)),
        (Q.map f).app _ ((Q.map swap).app _ q) = (Q.map (swap ≫ f)).app _ q := fun f => by
      rw [Q.map_comp]; rfl
    refine isWeakEquivalence_of_homotopyInverse _ (L ((Q.map (segalMorphism 2 1)).app _ q))
      (key x _ ((Q.map swap).app _ q) e (by rw [app, c₀]) (by rw [app, c₁]; exact hx)
        (by rw [app, cμ]; exact hμ)) (key _ x q e hx rfl hμ)
  -- the shear map of the homotopy product, fibre by fibre
  let w : (Q.obj (1 : ℕ)) ⊗ (Q.obj (1 : ℕ)) ⟶ (Q.obj (1 : ℕ)) ⊗ (Q.obj (1 : ℕ)) := lift (fst _ _) μ
  have hw : IsWeakEquivalence w := by
    have := fibration_fst (Q.obj (1 : ℕ)) (Q.obj (1 : ℕ))
    refine isWeakEquivalence_of_isWeakEquivalence_fibres (p := fst (Q.obj (1 : ℕ)) (Q.obj (1 : ℕ)))
      (q := fst (Q.obj (1 : ℕ))
      (Q.obj (1 : ℕ)))
      (lift_fst _ _) fun x => ⟨x, rfl, (Q.obj (1 : ℕ)), (Q.obj (1 : ℕ)), lift (SSet.const x) (𝟙 _),
        SSet.stdSimplex.isTerminalObj₀.from _, lift (SSet.const x) (𝟙 _),
        SSet.stdSimplex.isTerminalObj₀.from _, L x, ?_, ?_, ?_, hL x⟩
    iterate 2
      exact ⟨⟨by rw [lift_fst, SSet.comp_const]⟩, ⟨PullbackCone.IsLimit.mk _
        (fun c => c.fst ≫ snd _ _)
        (fun c => CartesianMonoidalCategory.hom_ext _ _
          (by rw [Category.assoc, lift_fst, c.condition, SSet.comp_const, SSet.comp_const])
          (by simp))
        (fun c => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (fun c m h₁ h₂ => by rw [← h₁, Category.assoc, lift_snd, Category.comp_id])⟩⟩
    simp only [w, L, comp_lift, lift_fst, Category.comp_id]
    rw [SSet.comp_const]
  refine (hs.comp hw).of_homotopyClass_eq ?_
  rw [gammaShear, comp_lift, lift_fst]
  exact HomotopyClass.mk_lift_congr rfl
    (by simpa [μ] using HomotopyClass.mk_comp_congr_left hsh (Q.map foldMorphism))

end Shear

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Let `A` be symmetric monoidal with Kan complexes as levels and let every point of `A⟨1⟩` at
the multi-index `K` have an inverse up to a path. For natural maps from `- ∧ ⟨2⟩` to the identity
that are at `⟨1⟩` the first Segal morphism and the fold map, the induced map at `⟨j⟩` to
`A⟨j⟩ × A⟨j⟩` is a weak homotopy equivalence. -/
theorem IsSymmetricMonoidal.isWeakEquivalence_shear_app (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
    (K : (Fin n → SimplexCategory)ᵒᵖ)
    (hinv : ∀ x : ((A.obj (1 : ℕ)).obj K) _⦋0⦌, ∃ (q : ((A.obj (2 : ℕ)).obj K) _⦋0⦌)
      (e : ((A.obj (0 : ℕ)).obj K) _⦋0⦌),
      SSet.π₀.mk (((A.map (segalMorphism 2 0)).app K).app _ q) = SSet.π₀.mk x ∧
        SSet.π₀.mk (((A.map foldMorphism).app K).app _ q) =
          SSet.π₀.mk (((A.map unitMorphism).app K).app _ e))
    {a b : smashRight.obj (2 : ℕ) ⟶ 𝟭 SegalGamma}
    (ha : a.app (1 : ℕ) = segalMorphism 2 0) (hb : b.app (1 : ℕ) = foldMorphism) (j : ℕ) :
    IsWeakEquivalence (lift ((A.map (a.app (j : ℕ))).app K) ((A.map (b.app (j : ℕ))).app K)) := by
  let Q : SegalGamma ⥤ SSet.{u} := A ⋙ (evaluation _ _).obj K
  have hsh : IsWeakEquivalence (gammaShear Q) :=
    isWeakEquivalence_shear (Q := Q) (fun m => kA m K) (fun m => hA.2 m K) hinv
  have := fun m => kA m K
  have := fun β : Fin j => kanComplex_tensor ((A.obj (1 : ℕ)).obj K) ((A.obj (1 : ℕ)).obj K)
  let S := (smashRight.obj (2 : ℕ)).obj (j : ℕ)
  have hS : IsWeakEquivalence (Pi.lift fun β : Fin j =>
      (A.map ((smashRight.obj (2 : ℕ)).map (segalMorphism j β))).app K) :=
    (hA.smashRight_obj_comp kA 2).2 j K
  have hR : IsWeakEquivalence (Pi.lift fun β : Fin j =>
      (A.map (segalMorphism j β)).app K ⊗ₘ (A.map (segalMorphism j β)).app K) :=
    isWeakEquivalence_pi_lift_tensorHom _ _ (hA.2 j K) (hA.2 j K)
  have : SSet.KanComplex ((A.obj ((smashRight.obj (2 : ℕ)).obj (1 : ℕ))).obj K) := kA _ K
  refine hR.of_comp_right ?_
  have e : lift ((A.map (a.app (j : ℕ))).app K) ((A.map (b.app (j : ℕ))).app K) ≫
      Pi.lift (fun β : Fin j =>
        (A.map (segalMorphism j β)).app K ⊗ₘ (A.map (segalMorphism j β)).app K) =
      Pi.lift (fun β : Fin j =>
          (A.map ((smashRight.obj (2 : ℕ)).map (segalMorphism j β))).app K) ≫
        Limits.Pi.map fun _ : Fin j =>
          lift ((A.map (a.app (1 : ℕ))).app K) ((A.map (b.app (1 : ℕ))).app K) := by
    refine Limits.Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.lift_π]
    erw [Limits.Pi.map_π, Limits.Pi.lift_π_assoc]
    rw [lift_map, comp_lift]
    simp only [← NatTrans.comp_app, ← A.map_comp]
    exact congrArg₂ (fun f g => lift ((A.map f).app K) ((A.map g).app K))
      (a.naturality (segalMorphism j β)).symm (b.naturality (segalMorphism j β)).symm
  refine (congrArg IsWeakEquivalence e).mpr ?_
  rw [ha, hb]
  have : ∀ _ : Fin j, SSet.KanComplex
      ((A.obj ((smashRight.obj (2 : ℕ)).obj (1 : ℕ))).obj K) := fun _ => kA _ K
  exact hS.comp (@isWeakEquivalence_pi_map _ _ _ _ this
    (fun _ => kanComplex_tensor _ _) _ fun _ => hsh)

end HigherCat
