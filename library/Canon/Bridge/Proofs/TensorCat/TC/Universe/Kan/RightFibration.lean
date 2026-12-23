import Canon.Bridge.Proofs.TensorCat.TC.Universe.Fibration.Right

/-!
# The fibres of right fibrations are Kan complexes

Restriction of maps over the base of a right fibration along an inclusion is a right fibration.
In a right fibration over a point every edge has an inverse, so edges lift forwards along such
restrictions, and the horns of index `0` are filled too.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Limits Opposite
open CartesianMonoidalCategory (fst snd lift toUnit)

universe u

namespace SSet

variable {S S' T X Q R : SSet.{u}}

/-- The map of a simplicial set to the point. -/
noncomputable abbrev toPt_o (Q : SSet.{u}) : Q ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from Q

/-- A composite of cosimplicial operators is determined by its effect on vertices. -/
theorem map_comp_map_eq {a b b' c : ℕ} (f₁ : ⦋a⦌ ⟶ ⦋b⦌) (g₁ : ⦋b⦌ ⟶ ⦋c⦌) (f₂ : ⦋a⦌ ⟶ ⦋b'⦌)
    (g₂ : ⦋b'⦌ ⟶ ⦋c⦌) (h : ∀ k, g₁.toOrderHom (f₁.toOrderHom k) = g₂.toOrderHom (f₂.toOrderHom k))
    {Z : SSet.{u}} (z : Δ[c] ⟶ Z) :
    stdSimplex.map f₁ ≫ stdSimplex.map g₁ ≫ z = stdSimplex.map f₂ ≫ stdSimplex.map g₂ ≫ z := by
  have e : f₁ ≫ g₁ = f₂ ≫ g₂ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) ((stdSimplex.map_comp f₁ g₁).symm.trans
    ((congrArg (fun u ↦ stdSimplex.map u) e).trans (stdSimplex.map_comp f₂ g₂)))).trans
      (Category.assoc _ _ _))

/-- A composite of cosimplicial operators which fixes every vertex is the identity. -/
theorem map_comp_map_self {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋a⦌)
    (h : ∀ k, g.toOrderHom (f.toOrderHom k) = k) {Z : SSet.{u}} (z : Δ[a] ⟶ Z) :
    stdSimplex.map f ≫ stdSimplex.map g ≫ z = z := by
  have e : f ≫ g = 𝟙 _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) ((stdSimplex.map_comp f g).symm.trans
    ((congrArg (fun u ↦ stdSimplex.map u) e).trans (stdSimplex.map_id _)))).trans
      (Category.id_comp _))

/-- A right anodyne map extends every map into a right fibration over the point. -/
theorem exists_extension {C W : SSet.{u}} {j : C ⟶ W} (hj : rightAnodyne j)
    (hQ : IsRightFibration_o (toPt_o Q)) (f : C ⟶ Q) : ∃ g, j ≫ g = f := by
  have sq : CommSq f j (toPt_o Q) (toPt_o W) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have := hj _ hQ
  exact ⟨sq.lift, sq.fac_left⟩

/-- Deforming a simplex towards a horn of positive index: at time `1` the vertex before `i`
goes to `i`. -/
noncomputable def hornPush {n : ℕ} (i : Fin (n + 2)) :
    (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1] where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k ↦ if (stdSimplex.asOrderHom x.2 k : ℕ) = 1 ∧
        (stdSimplex.asOrderHom x.1 k : ℕ) + 1 = i then i else stdSimplex.asOrderHom x.1 k,
      fun a b hab ↦ by
        have h₁ : (stdSimplex.asOrderHom x.1 a : ℕ) ≤ stdSimplex.asOrderHom x.1 b :=
          Fin.val_le_of_le ((stdSimplex.asOrderHom x.1).monotone hab)
        have h₂ : (stdSimplex.asOrderHom x.2 a : ℕ) ≤ stdSimplex.asOrderHom x.2 b :=
          Fin.val_le_of_le ((stdSimplex.asOrderHom x.2).monotone hab)
        have := (stdSimplex.asOrderHom x.2 b).isLt
        have := i.isLt
        simp only [Fin.le_def]
        split_ifs <;> omega⟩)
  naturality _ _ _ := rfl

/-- A simplex lies in a horn if some vertex other than the index is missing from it. -/
theorem mem_horn_of_missing {n : ℕ} {i : Fin (n + 2)} {m : SimplexCategoryᵒᵖ}
    (x : (Δ[n + 1] : SSet.{u}).obj m) (c : Fin (n + 2)) (hc : c ≠ i)
    (h : ∀ k, stdSimplex.asOrderHom x k ≠ c) : x ∈ Λ[n + 1, i].obj m := by
  rw [mem_horn_iff]
  intro hu
  rcases Set.eq_univ_iff_forall.1 hu c with ⟨k, hk⟩ | hk
  · exact h k hk
  · exact hc hk

/-- A simplex in a horn misses some vertex other than the index. -/
theorem exists_missing_of_mem_horn {n : ℕ} {i : Fin (n + 2)} {m : SimplexCategoryᵒᵖ}
    {x : (Δ[n + 1] : SSet.{u}).obj m} (hx : x ∈ Λ[n + 1, i].obj m) :
    ∃ c, c ≠ i ∧ ∀ k, stdSimplex.asOrderHom x k ≠ c := by
  rw [mem_horn_iff] at hx
  obtain ⟨c, hc⟩ := not_forall.1 (Set.eq_univ_iff_forall.not.1 hx)
  exact ⟨c, fun e ↦ hc (Or.inr e), fun k e ↦ hc (Or.inl ⟨k, e⟩)⟩

/-- Deforming towards a horn starts at the identity. -/
theorem ι₀_hornPush {n : ℕ} (i : Fin (n + 2)) :
    ι₀ ≫ hornPush.{u} i = 𝟙 (Δ[n + 1] : SSet.{u}) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  apply stdSimplex.objEquiv.injective
  ext k
  change ((if ((0 : Fin 2) : ℕ) = 1 ∧ (stdSimplex.asOrderHom y k : ℕ) + 1 = i then i
    else stdSimplex.asOrderHom y k : Fin (n + 2)) : ℕ) = (stdSimplex.asOrderHom y k : ℕ)
  rw [if_neg fun h ↦ Nat.zero_ne_one h.1]

/-- Deforming towards a horn of positive index keeps it and ends in it. -/
theorem horn_unionProd_le_preimage_hornPush {n : ℕ} {i : Fin (n + 2)} (hi : 0 < i) :
    (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).unionProd Λ[1, Fin.last 1] ≤
      (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage (hornPush i) := by
  rintro m ⟨x, e⟩ hz
  rcases hz with ⟨-, he⟩ | ⟨hx, -⟩
  · refine mem_horn_of_missing _ ⟨i - 1, by omega⟩ (fun h ↦ ?_) fun k h ↦ ?_
    · have := congrArg Fin.val h
      have : 0 < (i : ℕ) := hi
      simp only at *
      omega
    · have hk : (stdSimplex.asOrderHom e k : ℕ) = 1 := by
        rcases Fin.exists_fin_two.1 (⟨stdSimplex.asOrderHom e k, rfl⟩ :
            ∃ j : Fin 2, stdSimplex.asOrderHom e k = j) with h' | h'
        · refine absurd ?_ he
          ext j
          fin_cases j
          · exact iff_of_true (Or.inl ⟨k, h'⟩) trivial
          · simp
        · exact congrArg Fin.val h'
      have : (if (stdSimplex.asOrderHom e k : ℕ) = 1 ∧
          (stdSimplex.asOrderHom x k : ℕ) + 1 = i then i
          else stdSimplex.asOrderHom x k : Fin (n + 2)) = ⟨i - 1, by omega⟩ := h
      have := congrArg Fin.val this
      have : 0 < (i : ℕ) := hi
      split_ifs at * <;> simp only at * <;> omega
  · obtain ⟨c, hc, h⟩ := exists_missing_of_mem_horn hx
    refine mem_horn_of_missing _ c hc fun k ↦ ?_
    change (if _ then i else stdSimplex.asOrderHom x k) ≠ c
    split_ifs
    exacts [hc.symm, h k]

/-- The pushout product of an inclusion with a horn of positive index is right anodyne. -/
theorem rightAnodyne_unionProd_horn {B : SSet.{u}} (A : B.Subcomplex) {n : ℕ} {i : Fin (n + 2)}
    (hi : 0 < i) :
    rightAnodyne (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)).ι := by
  refine rightAnodyne_of_deformation _
    (lift (fst B Δ[n + 1] ▷ Δ[1] ≫ fst _ _) (snd B Δ[n + 1] ▷ Δ[1] ≫ hornPush i)) ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ι₀_comp_assoc, ι₀_hornPush,
        Category.comp_id, Category.id_comp]
  · rintro m ⟨⟨b, x⟩, e⟩ hz
    have key : ((x, e) : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).obj m) ∈
        ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).unionProd Λ[1, Fin.last 1]).obj m →
          (hornPush i).app m (x, e) ∈ Λ[n + 1, i].obj m :=
      fun h ↦ horn_unionProd_le_preimage_hornPush hi m h
    rcases hz with ⟨-, he⟩ | ⟨⟨-, hx⟩ | ⟨hb, -⟩, -⟩
    · exact Or.inl ⟨trivial, key (Or.inl ⟨trivial, he⟩)⟩
    · exact Or.inl ⟨trivial, key (Or.inr ⟨hx, trivial⟩)⟩
    · exact Or.inr ⟨hb, trivial⟩

/-- The sections of a right fibration form a right fibration over the point. -/
theorem isRightFibration_toPt_sectionSpace {q : X ⟶ T} (hq : IsRightFibration_o q) (p : S ⟶ T) :
    IsRightFibration_o (toPt_o (sectionSpace_o p q : SSet.{u})) := by
  intro n i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  let C := (⊥ : S.Subcomplex).unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  have hC : rightAnodyne C.ι := rightAnodyne_unionProd_horn ⊥ hi
  have hj : rightAnodyne (S ◁ Λ[n + 1, i].ι) := by
    let e : S ⊗ (Λ[n + 1, i] : SSet.{u}) ⟶ (C : SSet.{u}) :=
      Subfunctor.lift (S ◁ Λ[n + 1, i].ι) (by
        rintro m - ⟨x, rfl⟩
        exact Or.inl ⟨trivial, x.2.2⟩)
    have : IsIso e := by
      refine ⟨⟨{ app := fun m ↦ ↾fun z ↦ (z.1.1, ⟨z.1.2, ?_⟩) }, ?_, ?_⟩⟩
      · rcases z.2 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact h.elim
      · rfl
      · rfl
    exact (rightAnodyne.cancel_left_of_respectsIso e C.ι).2 hC
  have sq' : CommSq (uncurry (f ≫ (sectionSpace_o p q).ι)) (S ◁ Λ[n + 1, i].ι) q
      (fst S Δ[n + 1] ≫ p) := ⟨by simp [sectionSpace_o.uncurry_ι_comp]⟩
  have := hj _ hq
  refine ⟨⟨⟨sectionSpace_o.liftHom sq'.lift sq'.fac_right, ?_,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  apply (cancel_mono (sectionSpace_o p q).ι).1
  apply uncurry_injective
  rw [Category.assoc, uncurry_natural_left]
  change _ ◁ _ ≫ uncurry (curry sq'.lift) = _
  rw [uncurry_curry, sq'.fac_left]

/-- Restriction of sections along `A` lifts against the inclusion `K` if `q` lifts against their
pushout product. -/
theorem hasLiftingProperty_restrict {q : X ⟶ T} {B Y : SSet.{u}} (A : B.Subcomplex)
    (K : Y.Subcomplex) (hC : HasLiftingProperty (A.unionProd K).ι q) (p : B ⟶ T) :
    HasLiftingProperty K.ι (sectionSpace_o.restrict A.ι p q) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let C := A.unionProd K
  let k₁ := uncurry (f ≫ (sectionSpace_o p q).ι)
  let k₂ := uncurry (g ≫ (sectionSpace_o (A.ι ≫ p) q).ι)
  have w : A.ι ▷ (K : SSet.{u}) ≫ k₁ = (A : SSet.{u}) ◁ K.ι ≫ k₂ := by
    rw [← sectionSpace_o.uncurry_restrict, sq.w, Category.assoc, uncurry_natural_left]
  let c := (Subcomplex.unionProd.isPushout A K).desc k₁ k₂ w
  have sq' : CommSq c C.ι q (fst B Y ≫ p) := by
    refine ⟨(Subcomplex.unionProd.isPushout A K).hom_ext ?_ ?_⟩
    · rw [IsPushout.inl_desc_assoc, sectionSpace_o.uncurry_ι_comp, reassoc_of%
        Subcomplex.unionProd.ι₁_ι, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [IsPushout.inr_desc_assoc, sectionSpace_o.uncurry_ι_comp, reassoc_of%
        Subcomplex.unionProd.ι₂_ι, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  refine ⟨⟨⟨sectionSpace_o.liftHom sq'.lift sq'.fac_right, ?_, ?_⟩⟩⟩
  · apply (cancel_mono (sectionSpace_o p q).ι).1
    apply uncurry_injective
    rw [Category.assoc, uncurry_natural_left]
    change _ ◁ _ ≫ uncurry (curry sq'.lift) = k₁
    rw [uncurry_curry, ← Subcomplex.unionProd.ι₁_ι_assoc, sq'.fac_left, IsPushout.inl_desc]
  · apply (cancel_mono (sectionSpace_o (A.ι ≫ p) q).ι).1
    apply uncurry_injective
    rw [sectionSpace_o.uncurry_restrict]
    change _ ▷ _ ≫ uncurry (curry sq'.lift) = _
    rw [uncurry_curry, ← Subcomplex.unionProd.ι₂_ι_assoc, sq'.fac_left, IsPushout.inr_desc]

/-- Restriction of sections along an inclusion is a right fibration. -/
theorem isRightFibration_restrict {q : X ⟶ T} (hq : IsRightFibration_o q) {B : SSet.{u}}
    (A : B.Subcomplex) (p : B ⟶ T) :
    IsRightFibration_o (sectionSpace_o.restrict A.ι p q) :=
  fun _ _ hi ↦ hasLiftingProperty_restrict A _ (rightAnodyne_unionProd_horn A hi q hq) p

/-- Along a right fibration between right fibrations over the point, edges lift forwards. -/
theorem exists_edge_lift {π : Q ⟶ R} (hπ : IsRightFibration_o π) (hR : IsRightFibration_o (toPt_o R))
    (f : Δ[0] ⟶ Q) (h : Δ[1] ⟶ R) (hf : stdSimplex.δ 1 ≫ h = f ≫ π) :
    ∃ E : Δ[1] ⟶ Q, stdSimplex.δ 1 ≫ E = f ∧ E ≫ π = h := by
  -- a right inverse `r` of `h`
  let g : (Δ[0] : SSet.{u}) ⟶ R := stdSimplex.δ 0 ≫ h
  let cg : (Δ[1] : SSet.{u}) ⟶ R := stdSimplex.σ 0 ≫ g
  let f₂ : ∀ j : Fin 3, j ≠ 2 → ((Δ[1] : SSet.{u}) ⟶ R) := fun j _ ↦ if j = 0 then h else cg
  have hf₂ : horn.IsCompatible f₂ := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp [f₂] at hj hk hjk ⊢
    exact (map_comp_map_self (SimplexCategory.δ (0 : Fin 2)) (SimplexCategory.σ 0) (by
      decide) g).symm
  obtain ⟨s, hs⟩ := exists_extension (rightAnodyne_horn (n := 1) (i := (2 : Fin 3)) (by decide))
    hR hf₂.desc
  have hs₀ : stdSimplex.δ 0 ≫ s = h := by
    rw [← horn.ι_ι_assoc (2 : Fin 3) 0 (by decide), hs, hf₂.ι_desc]; simp [f₂]
  have hs₁ : stdSimplex.δ 1 ≫ s = cg := by
    rw [← horn.ι_ι_assoc (2 : Fin 3) 1 (by decide), hs, hf₂.ι_desc]; simp [f₂]
  -- so `r` is a left inverse too
  let f₃ : ∀ j : Fin 4, j ≠ 3 → ((Δ[2] : SSet.{u}) ⟶ R) := fun j _ ↦
    if j = 0 then s else if j = 1 then stdSimplex.σ 0 ≫ h else stdSimplex.σ 1 ≫ h
  have hf₃ : horn.IsCompatible f₃ := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp [f₃] at hj hk hjk ⊢
    · rw [hs₀]
      exact (map_comp_map_self (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.σ 0) (by
        decide) h).symm
    · rw [hs₁]
      exact map_comp_map_eq (SimplexCategory.σ 0) (SimplexCategory.δ (0 : Fin 2))
        (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.σ 1) (by decide) h
    · exact map_comp_map_eq (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.σ 0)
        (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.σ 1) (by decide) h
  obtain ⟨T₃, hT⟩ := exists_extension (rightAnodyne_horn (n := 2) (i := (3 : Fin 4)) (by decide))
    hR hf₃.desc
  let t := stdSimplex.δ 3 ≫ T₃
  have ht : ∀ j (hj : j ≠ (3 : Fin 4)), stdSimplex.δ j ≫ T₃ = f₃ j hj := fun j hj ↦ by
    rw [← horn.ι_ι_assoc (3 : Fin 4) j hj, hT, hf₃.ι_desc]
  have ht₂ : stdSimplex.δ 2 ≫ t = h := by
    refine (map_comp_map_eq (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ 3)
      (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ 2) (by decide) T₃).trans ?_
    rw [show stdSimplex.map (SimplexCategory.δ (2 : Fin 4)) ≫ T₃ = stdSimplex.σ 1 ≫ h from
      ht 2 (by decide)]
    exact map_comp_map_self (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.σ 1) (by decide) h
  have ht₁ : stdSimplex.δ 1 ≫ t = stdSimplex.σ 0 ≫ f ≫ π := by
    refine (map_comp_map_eq (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ 3)
      (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ 1) (by decide) T₃).trans ?_
    rw [show stdSimplex.map (SimplexCategory.δ (1 : Fin 4)) ≫ T₃ = stdSimplex.σ 0 ≫ h from
      ht 1 (by decide), ← hf]
    exact map_comp_map_eq (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.σ 0)
      (SimplexCategory.σ 0) (SimplexCategory.δ (1 : Fin 2)) (by decide) h
  -- lift `r` backwards, then the triangle
  let r : (Δ[1] : SSet.{u}) ⟶ R := stdSimplex.δ 0 ≫ t
  let f₁ : ∀ j : Fin 2, j ≠ 1 → ((Δ[0] : SSet.{u}) ⟶ Q) := fun _ _ ↦ f
  have hr : stdSimplex.δ 0 ≫ r = f ≫ π := by
    refine (map_comp_map_eq (SimplexCategory.δ (0 : Fin 2)) (SimplexCategory.δ (0 : Fin 3))
      (SimplexCategory.δ (0 : Fin 2)) (SimplexCategory.δ (1 : Fin 3)) (by decide) t).trans ?_
    rw [show stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ t = _ from ht₁]
    exact map_comp_map_self (SimplexCategory.δ (0 : Fin 2)) (SimplexCategory.σ 0) (by decide) _
  have hf₁ : horn.IsCompatible (i := (1 : Fin 2)) f₁ := trivial
  have sq₁ : CommSq hf₁.desc (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι π r := by
    refine ⟨horn.hom_ext' fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by revert hj; fin_cases j <;> simp
    rw [hf₁.ι_desc_assoc, horn.ι_ι_assoc, hr]
  have := hπ 0 1 (by decide)
  have hR₁ : stdSimplex.δ 0 ≫ sq₁.lift = f := by
    rw [← horn.ι_ι_assoc (1 : Fin 2) 0 (by decide), sq₁.fac_left, hf₁.ι_desc]
  let f₀ : ∀ j : Fin 3, j ≠ 2 → ((Δ[1] : SSet.{u}) ⟶ Q) := fun j _ ↦
    if j = 0 then sq₁.lift else stdSimplex.σ 0 ≫ f
  have hf₀ : horn.IsCompatible f₀ := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp [f₀] at hj hk hjk ⊢
    rw [hR₁]
    exact (map_comp_map_self (SimplexCategory.δ (0 : Fin 2)) (SimplexCategory.σ 0) (by
      decide) f).symm
  have sq₂ : CommSq hf₀.desc (Λ[2, 2] : (Δ[2] : SSet.{u}).Subcomplex).ι π t := by
    refine ⟨horn.hom_ext' fun j hj ↦ ?_⟩
    rw [hf₀.ι_desc_assoc, horn.ι_ι_assoc]
    fin_cases j <;> simp [f₀] at hj ⊢
    · rfl
    · exact ht₁.symm
  have := hπ 1 2 (by decide)
  refine ⟨stdSimplex.δ 2 ≫ sq₂.lift, ?_, by rw [Category.assoc, sq₂.fac_right, ht₂]⟩
  refine (map_comp_map_eq (SimplexCategory.δ (1 : Fin 2)) (SimplexCategory.δ (2 : Fin 3))
    (SimplexCategory.δ (1 : Fin 2)) (SimplexCategory.δ (1 : Fin 3)) (by decide) sq₂.lift).trans ?_
  have h₁ : stdSimplex.δ 1 ≫ sq₂.lift = stdSimplex.σ 0 ≫ f := by
    rw [← horn.ι_ι_assoc (2 : Fin 3) 1 (by decide), sq₂.fac_left, hf₀.ι_desc]
    simp [f₀]
  rw [show stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ sq₂.lift = _ from h₁]
  exact map_comp_map_self (SimplexCategory.δ (1 : Fin 2)) (SimplexCategory.σ 0) (by decide) f

/-- Deforming a simplex towards the horn of index `0`: at time `0` the vertex `1` goes to `0`. -/
noncomputable def hornPull (n : ℕ) : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1] where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k ↦ if (stdSimplex.asOrderHom x.2 k : ℕ) = 0 ∧
        (stdSimplex.asOrderHom x.1 k : ℕ) = 1 then 0 else stdSimplex.asOrderHom x.1 k,
      fun a b hab ↦ by
        have h₁ : (stdSimplex.asOrderHom x.1 a : ℕ) ≤ stdSimplex.asOrderHom x.1 b :=
          Fin.val_le_of_le ((stdSimplex.asOrderHom x.1).monotone hab)
        have h₂ : (stdSimplex.asOrderHom x.2 a : ℕ) ≤ stdSimplex.asOrderHom x.2 b :=
          Fin.val_le_of_le ((stdSimplex.asOrderHom x.2).monotone hab)
        have h₀ : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
        simp only [Fin.le_def]
        split_ifs <;> omega⟩)
  naturality _ _ _ := rfl

/-- A right fibration over the point is a Kan complex. -/
theorem kanComplex_of_isRightFibration {K : SSet.{u}} (hK : IsRightFibration_o (toPt_o K)) :
    KanComplex K := by
  rw [KanComplex.iff]
  intro n i f hfam
  suffices ∃ φ : (Δ[n + 1] : SSet.{u}) ⟶ K, Λ[n + 1, i].ι ≫ φ = hfam.desc by
    obtain ⟨φ, hφ⟩ := this
    exact ⟨φ, fun j hj ↦ by rw [← horn.ι_ι_assoc i j hj, hφ, hfam.ι_desc]⟩
  generalize hfam.desc = g
  by_cases hi : i = 0
  swap
  · exact exists_extension (rightAnodyne_horn hi) hK g
  subst hi
  let Λ : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, 0]
  let p : (Δ[n + 1] : SSet.{u}) ⟶ Δ[0] := toPt_o _
  have hπ := isRightFibration_restrict hK Λ p
  have hR := isRightFibration_toPt_sectionSpace hK (Λ.ι ≫ p)
  let P₀ : (Δ[n + 1] : SSet.{u}) ⟶ Λ := Subfunctor.lift (ι₀ ≫ hornPull n) (by
    rintro m - ⟨x, rfl⟩
    refine mem_horn_of_missing _ 1 one_ne_zero fun k ↦ ?_
    change (if ((0 : Fin 2) : ℕ) = 0 ∧ (stdSimplex.asOrderHom x k : ℕ) = 1 then 0
      else stdSimplex.asOrderHom x k) ≠ (1 : Fin (n + 2))
    split_ifs with h
    · exact zero_ne_one
    · exact fun e ↦ h ⟨rfl, congrArg Fin.val e⟩)
  let P : (Λ : SSet.{u}) ⊗ Δ[1] ⟶ Λ := Subfunctor.lift (Λ.ι ▷ Δ[1] ≫ hornPull n) (by
    rintro m - ⟨⟨x, e⟩, rfl⟩
    obtain ⟨c, hc, h⟩ := exists_missing_of_mem_horn x.2
    refine mem_horn_of_missing _ c hc fun k ↦ ?_
    change (if _ then 0 else stdSimplex.asOrderHom x.1 k) ≠ c
    split_ifs
    exacts [hc.symm, h k])
  let f₀ : (Δ[0] : SSet.{u}) ⟶ sectionSpace_o p (toPt_o K) :=
    sectionSpace_o.liftHom (fst _ _ ≫ P₀ ≫ g) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let h : (Δ[1] : SSet.{u}) ⟶ sectionSpace_o (Λ.ι ≫ p) (toPt_o K) :=
    sectionSpace_o.liftHom (P ≫ g) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hf : stdSimplex.δ 1 ≫ h = f₀ ≫ sectionSpace_o.restrict Λ.ι p (toPt_o K) := by
    apply (cancel_mono (sectionSpace_o (Λ.ι ≫ p) (toPt_o K)).ι).1
    apply uncurry_injective
    rw [sectionSpace_o.uncurry_restrict, Category.assoc, uncurry_natural_left]
    change _ ◁ _ ≫ uncurry (curry (P ≫ g)) = _ ▷ _ ≫ uncurry (curry (fst _ _ ≫ P₀ ≫ g))
    rw [uncurry_curry, uncurry_curry]
    have e : (Λ : SSet.{u}) ◁ stdSimplex.δ 1 ≫ P = Λ.ι ▷ Δ[0] ≫ fst _ _ ≫ P₀ := by
      rw [← cancel_mono Λ.ι]
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
      apply stdSimplex.objEquiv.injective
      ext k
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      change (((if ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
          (stdSimplex.asOrderHom y.2 k) : ℕ) = 0
        ∧ (stdSimplex.asOrderHom y.1.1 k : ℕ) = 1 then 0 else stdSimplex.asOrderHom y.1.1 k) :
          Fin (n + 2)) : ℕ) =
        ((if ((0 : Fin 2) : ℕ) = 0 ∧ (stdSimplex.asOrderHom y.1.1 k : ℕ) = 1 then 0
          else stdSimplex.asOrderHom y.1.1 k : Fin (n + 2)) : ℕ)
      rw [show stdSimplex.asOrderHom y.2 k = (0 : Fin 1) from Subsingleton.elim _ _]
      rfl
    rw [reassoc_of% e]
  obtain ⟨E, -, hE⟩ := exists_edge_lift hπ hR f₀ h hf
  refine ⟨ι₁ ≫ uncurry (E ≫ (sectionSpace_o p (toPt_o K)).ι), ?_⟩
  have hE' := congrArg (fun u ↦ uncurry (u ≫ (sectionSpace_o (Λ.ι ≫ p) (toPt_o K)).ι)) hE
  simp only [sectionSpace_o.uncurry_restrict] at hE'
  rw [← ι₁_comp_assoc, hE']
  change ι₁ ≫ uncurry (curry (P ≫ g)) = g
  rw [uncurry_curry, ← Category.assoc]
  have e : ι₁ ≫ P = 𝟙 (Λ : SSet.{u}) := by
    rw [← cancel_mono Λ.ι]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    apply stdSimplex.objEquiv.injective
    ext k
    exact congrArg Fin.val (if_neg (c := ((1 : Fin 2) : ℕ) = 0 ∧
      (stdSimplex.asOrderHom y.1 k : ℕ) = 1) (t := (0 : Fin (n + 2)))
      (e := stdSimplex.asOrderHom y.1 k) fun h ↦ Nat.one_ne_zero h.1)
  rw [e, Category.id_comp]

/-- The simplicial sets of sections of a right fibration are Kan complexes. -/
theorem kanComplex_sectionSpace {q : X ⟶ T} (hq : IsRightFibration_o q) (p : S ⟶ T) :
    KanComplex (sectionSpace_o p q : SSet.{u}) :=
  kanComplex_of_isRightFibration (isRightFibration_toPt_sectionSpace hq p)

end SSet
