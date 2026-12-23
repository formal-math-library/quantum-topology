import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.MarkedArrowFibres
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows

/-!
# Marked arrows along a map over the base

A map `φ : C ⟶ C₀` over a base that preserves coCartesian edges gives a map from the coCartesian
arrows of `C` over marked arrows to the pairs of such an arrow of `C₀` and a lift of its end.
If `φ` is an inner fibration and an isofibration on each fibre, so is this map.

## Main results

* `InfinityCat.markedArrows.innerFibration_compare`
* `InfinityCat.markedArrows.isIsofibration_fibreMap_compare`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed SSet

namespace InfinityCat.markedArrows

variable {C C₀ : SSet.{u}} {D : Type u} [Category.{0} D] (φ : C ⟶ C₀) (p₀ : C₀ ⟶ nerve D)
  (m : nerve D ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D))
  (hφ : ∀ e, IsCoCartesianEdge (φ ≫ p₀) e → IsCoCartesianEdge p₀ (φ.app _ e))

include hφ

/-- The images of marked arrows are marked arrows. -/
theorem range_map_le :
    Subcomplex.range ((markedArrows (φ ≫ p₀) m).ι ≫ (ihom (Δ[1] : SSet.{u})).map φ) ≤
      markedArrows p₀ m := by
  refine range_le _ ?_ fun x => ?_
  · rw [Category.assoc, ← Functor.map_comp, ι_map, target, Category.assoc _ _ (arrowEnd C₀ 1),
      map_arrowEnd]
    simp only [Category.assoc]
  · have h := hφ _ (isCoCartesianEdge_vertex x)
    rw [ihomEdge_app, uncurry_natural_right, ← Category.assoc, SSet.yonedaEquiv_comp,
      ← ihomEdge_app]
    exact h

/-- The image of a marked arrow. -/
noncomputable abbrev image : (markedArrows (φ ≫ p₀) m : SSet.{u}) ⟶ markedArrows p₀ m :=
  Subcomplex.lift _ (range_map_le φ p₀ m hφ)

/-- The image of a marked arrow ends at the image of its end. -/
theorem image_target : image φ p₀ m hφ ≫ target p₀ m = target (φ ≫ p₀) m ≫ φ := by
  rw [target, ← Category.assoc, Subcomplex.lift_ι, Category.assoc, map_arrowEnd, target,
    Category.assoc]

/-- The map that sends a marked arrow to its image and its end. -/
noncomputable abbrev compare :
    (markedArrows (φ ≫ p₀) m : SSet.{u}) ⟶ pullback (target p₀ m) φ :=
  pullback.lift (image φ p₀ m hφ) (target (φ ≫ p₀) m) (image_target φ p₀ m hφ)

/-- The comparison lies over the base. -/
theorem compare_snd_comp :
    compare φ p₀ m hφ ≫ pullback.snd _ _ ≫ φ ≫ p₀ = target (φ ≫ p₀) m ≫ φ ≫ p₀ := by
  rw [pullback.lift_snd_assoc]

/-- The comparison with the pairs of an image and an end is an inner fibration. -/
theorem innerFibration_compare [InnerFibration φ] : InnerFibration (compare φ p₀ m hφ) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {g t} sq => ?_⟩
  have w₁ : g ≫ image φ p₀ m hφ =
      (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι ≫ t ≫ pullback.fst _ _ := by
    rw [← Category.assoc, ← sq.w, Category.assoc, pullback.lift_fst]
  have w₂ : g ≫ target (φ ≫ p₀) m =
      (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι ≫ t ≫ pullback.snd _ _ :=
    (congrArg (g ≫ ·) (pullback.lift_snd _ _ (image_target φ p₀ m hφ)).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.snd _ _) sq.w).trans (Category.assoc _ _ _)))
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_arrows_inner (q := φ) _
    (innerAnodyneExtensions.horn_ι h0 hn)
    (uncurry (g ≫ (markedArrows (φ ≫ p₀) m).ι)) (t ≫ pullback.snd _ _)
    (uncurry ((t ≫ pullback.fst _ _) ≫ (markedArrows p₀ m).ι))
    (by rw [lift_const_uncurry, Category.assoc]; exact w₂)
    (by
      rw [← uncurry_natural_right, ← uncurry_natural_left, ← Category.assoc _ (t ≫ _), ← w₁,
        Category.assoc, Category.assoc, Subcomplex.lift_ι])
    (by rw [lift_const_uncurry, Category.assoc, Category.assoc, ← pullback.condition]
        rfl)
  have hend : curry l ≫ arrowEnd C 1 = t ≫ pullback.snd _ _ := by rw [curry_arrowEnd, hl₂]
  have himg : curry l ≫ (ihom (Δ[1] : SSet.{u})).map φ =
      (t ≫ pullback.fst _ _) ≫ (markedArrows p₀ m).ι := by
    rw [← curry_natural_right, hl₃, curry_uncurry]
  have hle : Subcomplex.range (curry l) ≤ markedArrows (φ ≫ p₀) m :=
    range_le (curry l)
      (by
        rw [Functor.map_comp, ← Category.assoc, himg, Category.assoc, ι_map, hend,
          Category.assoc, pullback.condition_assoc]
        simp only [Category.assoc])
      fun y => by
        have hy : y ∈ (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
          rw [horn_obj_zero]; trivial
        have e : (curry l).app _ y =
            ((Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι ≫ curry l).app _ ⟨y, hy⟩ := rfl
        rw [e, ← curry_natural_left, hl₁, curry_uncurry]
        exact isCoCartesianEdge_vertex (g.app _ ⟨y, hy⟩)
  refine ⟨⟨⟨Subcomplex.lift (curry l) hle, ?_, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [← cancel_mono (markedArrows (φ ≫ p₀) m).ι, Category.assoc, Subcomplex.lift_ι,
      ← curry_natural_left, hl₁, curry_uncurry]
  · rw [Category.assoc, pullback.lift_fst, ← cancel_mono (markedArrows p₀ m).ι, ← himg,
      Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, Subcomplex.lift_ι, hend]

/-- On each fibre over the base the comparison with the pairs of an image and an end is an
isofibration. -/
theorem isIsofibration_fibreMap_compare [InnerFibration φ] (hp₀ : InnerFibration p₀)
    (hφi : ∀ s, IsIsofibration (fibreMap φ (rfl : φ ≫ p₀ = _) s))
    (hq : IsCoCartesianFibration (target (φ ≫ p₀) m ≫ φ ≫ p₀))
    (hqD : InnerFibration (pullback.snd (target p₀ m) φ ≫ φ ≫ p₀))
    (hco : ∀ e, IsCoCartesianEdge (φ ≫ p₀)
        (((markedArrows (φ ≫ p₀) m).ι ≫ arrowEnd C 0).app _ e) →
      IsCoCartesianEdge (target (φ ≫ p₀) m ≫ φ ≫ p₀) e) (s : (nerve D) _⦋0⦌) :
    IsIsofibration (fibreMap (compare φ p₀ m hφ) (compare_snd_comp φ p₀ m hφ) s) := by
  have := hp₀
  have : InnerFibration (φ ≫ p₀) :=
    ⟨MorphismProperty.comp_mem _ _ _ InnerFibration.mem InnerFibration.mem⟩
  have : Quasicategory C₀ := quasicategory_of_innerFibration p₀
  have : Quasicategory C := quasicategory_of_innerFibration (φ ≫ p₀)
  have := hq.1
  have := hqD
  have hT := innerFibration_compare φ p₀ m hφ
  let q := target (φ ≫ p₀) m ≫ φ ≫ p₀
  let qD := pullback.snd (target p₀ m) φ ≫ φ ≫ p₀
  have hinner : ∀ {q' : (markedArrows (φ ≫ p₀) m : SSet.{u}) ⟶ nerve D}
      (h : compare φ p₀ m hφ ≫ qD = q'), InnerFibration (fibreMap (compare φ p₀ m hφ) h s) := by
    rintro _ rfl
    exact innerFibration_fibreMap qD (compare φ p₀ m hφ) s
  refine ⟨quasicategory_fibre q s, quasicategory_fibre qD s,
    hinner (compare_snd_comp φ p₀ m hφ), fun x y f hf => ?_⟩
  -- the arrow, the edge at its end and the square downstairs
  let pair : (Δ[1] : SSet.{u}) ⟶ pullback (target p₀ m) φ := SSet.yonedaEquiv.symm f.edge.1
  let k₀ : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C₀ :=
    pair ≫ pullback.fst _ _ ≫ (markedArrows p₀ m).ι
  let α : (Δ[1] : SSet.{u}) ⟶ C :=
    lift (𝟙 _) (SSet.const x.1.1) ≫ (ihom.ev (Δ[1] : SSet.{u})).app C
  let ε : (Δ[1] : SSet.{u}) ⟶ C := pair ≫ pullback.snd _ _
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  let B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  let K := uncurry k₀
  have hBl : lift (SSet.const (v 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ B =
      lift (𝟙 _) (SSet.const (v 0)) := by rw [comp_lift, lift_snd, lift_fst]
  have hBr : ∀ i, lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (v i)) ≫ B =
      lift (SSet.const (v i)) (𝟙 _) := fun i => by rw [comp_lift, lift_snd, lift_fst]
  have hc : ∀ {X Y : SSet.{u}} (y : Y _⦋0⦌) (z : X _⦋0⦌),
      (SSet.const y : X ⟶ Y).app _ z = y := fun y z => by simp
  have hend : ∀ i, (arrowEnd C i).app _ x.1.1 = α.app _ (v i) := fun i => by
    change ((ihom.ev (Δ[1] : SSet.{u})).app C).app _
        ((SSet.const (v i) : (ihom (Δ[1] : SSet.{u})).obj C ⟶ Δ[1]).app _ x.1.1, x.1.1) =
      ((ihom.ev (Δ[1] : SSet.{u})).app C).app _
        (v i, (SSet.const x.1.1 : (Δ[1] : SSet.{u}) ⟶ _).app _ (v i))
    rw [hc, hc]
  have hpair : pair.app _ (v 0) = (compare φ p₀ m hφ).app _ x.1 := by
    rw [yonedaEquiv_symm_app_zero]
    exact congrArg Subtype.val f.src_eq
  have hxs : ε.app _ (v 0) = (target (φ ≫ p₀) m).app _ x.1 :=
    (congrArg ((pullback.snd (target p₀ m) φ).app _) hpair).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_snd _ _ (image_target φ p₀ m hφ)) _) x.1)
  have hk₀ : k₀.app _ (v 0) = ((ihom (Δ[1] : SSet.{u})).map φ).app _ x.1.1 :=
    (congrArg ((pullback.fst (target p₀ m) φ ≫ (markedArrows p₀ m).ι).app _) hpair).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((pullback.lift_fst_assoc _ _ (image_target φ p₀ m hφ) _).trans
          (Subcomplex.lift_ι _ _)) _) x.1)
  have hα : α ≫ φ = lift (SSet.const (v 0)) (𝟙 _) ≫ B ≫ K := by
    have e₂ : lift (𝟙 _) (SSet.const (v 0)) ≫ K =
        lift (𝟙 _) (SSet.const (k₀.app _ (v 0))) ≫ (ihom.ev (Δ[1] : SSet.{u})).app C₀ := by
      rw [show K = uncurry k₀ from rfl, uncurry_eq, lift_whiskerLeft_assoc, SSet.const_comp]
    rw [← Category.assoc _ B, hBl, e₂, hk₀, Category.assoc, ← ihom.ev_naturality,
      lift_whiskerLeft_assoc, SSet.const_comp]
  have hεK : ε ≫ φ = lift (𝟙 _) (SSet.const (v 1)) ≫ B ≫ K := by
    rw [← Category.assoc _ B, hBr, lift_const_uncurry, Category.assoc, ← pullback.condition]
    simp only [k₀, Category.assoc]
  -- lift the invertible edge at the start along the map of fibres
  let z : (nerve D) _⦋0⦌ := (m ≫ arrowEnd _ 0).app _ s
  let η : (Δ[1] : SSet.{u}) ⟶ C₀ := k₀ ≫ arrowEnd C₀ 0
  have hη : lift (𝟙 _) (SSet.const (v 0)) ≫ B ≫ K = η := by
    rw [← Category.assoc, hBr, lift_const_uncurry]
  have hηz : η ≫ p₀ = SSet.const z := by
    have e : pair ≫ qD = SSet.const s := by
      have : pair = SSet.yonedaEquiv.symm f.edge ≫ (fibre qD s).ι := by
        rw [SSet.yonedaEquiv_symm_comp]; rfl
      rw [this, Category.assoc, fibre_ι_comp, comp_const]
    have e' : k₀ ≫ (ihom (Δ[1] : SSet.{u})).map p₀ = (pair ≫ qD) ≫ m := by
      simp only [k₀, qD, Category.assoc, ι_map]
      exact congrArg (pair ≫ ·) (pullback.condition_assoc (p₀ ≫ m))
    rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, e', e, SSet.const_comp,
      SSet.const_comp]
    rfl
  have hηi : C₀.IsInvertibleEdge (SSet.yonedaEquiv η) := by
    obtain ⟨I⟩ := hf
    refine ⟨((I.map (fibre qD s).ι).map (pullback.fst _ _ ≫ (markedArrows p₀ m).ι ≫
      arrowEnd C₀ 0)).ofEq ?_⟩
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hk₀d : k₀ = pair ≫ pullback.fst _ _ ≫ (markedArrows p₀ m).ι := rfl
  have hKd : K = uncurry k₀ := rfl
  clear_value η K k₀
  have haux : ∀ {Z : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Z) (a b : (Δ[1] : SSet.{u}) ⟶ Z),
      lift (𝟙 _) (SSet.const (v 0)) ≫ g = a → b = lift (SSet.const (v 0)) (𝟙 _) ≫ g →
        a.app _ (v 0) = b.app _ (v 0) := by
    intro Z g a b e₁ e₂
    subst e₁ e₂
    change g.app _ (v 0, (SSet.const (v 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app _ (v 0)) =
      g.app _ ((SSet.const (v 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app _ (v 0), v 0)
    rw [hc]
  have hη₀ : η.app _ (v 0) = φ.app _ (α.app _ (v 0)) := haux (B ≫ K) η (α ≫ φ) hη hα
  clear_value z
  have hx₀ : α.app _ (v 0) ∈ (fibre (φ ≫ p₀) z).obj (op ⦋0⦌) := by
    refine (Subcomplex.mem_ofSimplex_obj_iff z _).2 ⟨𝟙 _, ?_⟩
    refine (ConcreteCategory.congr_hom ((nerve D).map_id _) z).trans ?_
    have e : p₀.app _ (η.app _ (v 0)) = z :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hηz _) (v 0)).trans (hc _ _)
    exact e.symm.trans (congrArg (p₀.app _) hη₀)
  let η' : (Δ[1] : SSet.{u}) ⟶ (fibre p₀ z : SSet.{u}) :=
    Subcomplex.lift η (range_le_fibre p₀ z _ hηz)
  let ζ : Edge ((fibreMap φ rfl z).app _ ⟨_, hx₀⟩) ((fibre p₀ z : SSet.{u}).δ 0
      (SSet.yonedaEquiv η')) :=
    Edge.mk (SSet.yonedaEquiv η')
      (by rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]; exact Subtype.ext hη₀) rfl
  have hζ : Nonempty ζ.InvStruct := by
    refine IsCoCartesianEdge.invStruct_fibre ζ ?_
    obtain ⟨J⟩ := hηi
    exact isCoCartesianEdge_of_isInvertibleEdge hp₀ (Edge.mk' (SSet.yonedaEquiv η))
      ⟨J.ofEq rfl⟩
  obtain ⟨x', e, ⟨J⟩, he⟩ := (hφi z).2.2.2 _ _ ζ hζ
  let ε' : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge.1
  have hε'φ : ε' ≫ φ = lift (𝟙 _) (SSet.const (v 0)) ≫ B ≫ K := by
    rw [hη, SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_eq]
    exact congrArg Subtype.val he
  have hε'₀ : ε'.app _ (v 0) = α.app _ (v 0) := by
    rw [yonedaEquiv_symm_app_zero]
    exact congrArg Subtype.val e.src_eq
  have hε'inv : C.IsInvertibleEdge (SSet.yonedaEquiv ε') := by
    rw [Equiv.apply_symm_apply]
    exact ⟨(J.map (fibre (φ ≫ p₀) z).ι).ofEq rfl⟩
  obtain ⟨l, hlφ, hl₀, hlε', hl₁⟩ := exists_lift_arrow_square (q := φ) α (B ≫ K) ε' ε hα hε'₀
    (hxs.trans (hend 1)) hε'φ hεK hε'inv
  -- the edge of marked arrows
  let k : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry (B ≫ l)
  have hk₁ : k ≫ arrowEnd C 1 = ε := by
    rw [curry_arrowEnd, ← Category.assoc, comp_lift, lift_snd, lift_fst, hl₁]
  have hkφ : k ≫ (ihom (Δ[1] : SSet.{u})).map φ = k₀ := by
    rw [← curry_natural_right, Category.assoc, hlφ, ← Category.assoc,
      show B ≫ B = 𝟙 _ by rw [comp_lift, lift_snd, lift_fst, lift_fst_snd], Category.id_comp,
      hKd, curry_uncurry]
  have hkv : ∀ i, ihomEdge (k.app _ (v i)) =
      SSet.yonedaEquiv (lift (SSet.const (v i)) (𝟙 _) ≫ l) := fun i => by
    rw [ihomEdge_app, uncurry_curry, ← Category.assoc, comp_lift, lift_snd, lift_fst]
  have hp : InnerFibration (φ ≫ p₀) := ‹_›
  have hε'co : IsCoCartesianEdge (φ ≫ p₀)
      (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (v 0)) ≫ l)) := by
    rw [hlε', Equiv.apply_symm_apply]
    exact isCoCartesianEdge_of_isInvertibleEdge hp (e.map (fibre (φ ≫ p₀) z).ι)
      ⟨(J.map (fibre (φ ≫ p₀) z).ι).ofEq rfl⟩
  have hεco : IsCoCartesianEdge (φ ≫ p₀)
      (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (v 1)) ≫ l)) := by
    rw [hl₁, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    obtain ⟨I⟩ := hf
    exact isCoCartesianEdge_of_isInvertibleEdge hp
      ((f.map (fibre qD s).ι).map (pullback.snd _ _))
      ⟨((I.map (fibre qD s).ι).map (pullback.snd _ _)).ofEq rfl⟩
  have hvert : ∀ w : (Δ[1] : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge (φ ≫ p₀) (ihomEdge (k.app _ w)) := by
    intro w
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    have hαco : IsCoCartesianEdge (φ ≫ p₀) (SSet.yonedaEquiv α) :=
      isCoCartesianEdge_vertex x.1
    fin_cases i
    · exact (hkv 0).symm ▸ hl₀.symm ▸ hαco
    · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, hkv 1]
      exact isCoCartesianEdge_square hp l (hl₀.symm ▸ hαco) hε'co hεco
  let e' : (Δ[1] : SSet.{u}) ⟶ (markedArrows (φ ≫ p₀) m : SSet.{u}) :=
    Subcomplex.lift k (range_le k (by
      rw [Functor.map_comp, reassoc_of% hkφ, hk₁]
      simp only [hk₀d, ε, Category.assoc, ι_map]
      exact congrArg (pair ≫ ·) (pullback.condition_assoc (p₀ ≫ m))) hvert)
  have he't : e' ≫ compare φ p₀ m hφ = pair := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ← cancel_mono (markedArrows p₀ m).ι,
        Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, hkφ, hk₀d,
        Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, Subcomplex.lift_ι, hk₁]
  have he'q : e' ≫ q = SSet.const s := by
    refine (congrArg (e' ≫ ·) (compare_snd_comp φ p₀ m hφ).symm).trans ?_
    rw [← Category.assoc e', he't]
    have : pair = SSet.yonedaEquiv.symm f.edge ≫ (fibre qD s).ι := by
      rw [SSet.yonedaEquiv_symm_comp]; rfl
    rw [this, Category.assoc, fibre_ι_comp, comp_const]
  let E : (Δ[1] : SSet.{u}) ⟶ (fibre q s : SSet.{u}) :=
    Subcomplex.lift e' (range_le_fibre q s _ he'q)
  have hE₀ : (fibre q s : SSet.{u}).δ 1 (SSet.yonedaEquiv E) = x := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    change (curry (B ≫ l)).app _ (v 0) = x.1.1
    have e₀ : SSet.const (v 0) ≫ curry (B ≫ l) =
        (SSet.const x.1.1 : (Δ[0] : SSet.{u}) ⟶ _) := by
      refine uncurry_injective ?_
      rw [uncurry_natural_left, uncurry_curry, uncurry_eq]
      have e₁ : (Δ[1] : SSet.{u}) ◁ (SSet.const (v 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ B ≫ l =
          fst _ _ ≫ α := by
        rw [← hl₀, ← Category.assoc, ← Category.assoc (fst _ _)]
        congr 1
      rw [e₁, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
      congr 1
    exact ((congrArg ((curry (B ≫ l)).app _) (hc (v 0) _).symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app e₀ _) (stdSimplex.obj₀Equiv.symm 0))).trans
      (hc _ _)
  refine ⟨_, Edge.mk (SSet.yonedaEquiv E) hE₀ rfl, ?_, Subtype.ext ?_⟩
  · have hco' : IsCoCartesianEdge q (SSet.yonedaEquiv E).1 := by
      refine hco _ ?_
      have e₀ : ((markedArrows (φ ≫ p₀) m).ι ≫ arrowEnd C 0).app _ (SSet.yonedaEquiv E).1 =
          SSet.yonedaEquiv (e' ≫ (markedArrows (φ ≫ p₀) m).ι ≫ arrowEnd C 0) :=
        (SSet.yonedaEquiv_comp e' _).symm
      rw [e₀, ← Category.assoc, Subcomplex.lift_ι, curry_arrowEnd, ← Category.assoc, comp_lift,
        lift_snd, lift_fst]
      exact hε'co
    have := quasicategory_fibre q s
    exact ((isInvertibleEdge_iff_isEquivalenceEdge _).1
      (hq.isInvertibleEdge_fibre _ hco')).map fun I => I.ofEq rfl
  · change (compare φ p₀ m hφ).app _ (SSet.yonedaEquiv e') = f.edge.1
    rw [← SSet.yonedaEquiv_comp, he't, Equiv.apply_symm_apply]

end InfinityCat.markedArrows
