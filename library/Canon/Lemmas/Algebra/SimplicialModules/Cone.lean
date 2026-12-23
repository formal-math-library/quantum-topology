import Canon.Lemmas.Algebra.SimplicialModules.Total

/-!
# The cone of a map of simplicial modules with differentials

A map of simplicial modules with differentials is bijective on the homology of totalizations
exactly when the totalization of its cone is exact.

## Main definitions and results

* `SimplicialDifferential.prodModule`, `coneMap`, `coneSign`.
* `SimplicialDifferential.IsHomologyEquiv`, `IsTotalEquiv f d d'`: bijectivity on total homology.
* `SimplicialDifferential.exact_totalMap_coneMap_iff`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory DirectSum

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  (K L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))

/-- The simplicial abelian group of pairs. -/
noncomputable def prodGroup : SimplexCategoryᵒᵖ ⥤ Ab.{u} where
  obj n := AddCommGrpCat.of (K.obj n × L.obj n)
  map f := AddCommGrpCat.ofHom
    ((K.presheaf.map f).hom.prodMap (L.presheaf.map f).hom)
  map_id n := AddCommGrpCat.ext fun (x : K.obj n × L.obj n) => by
    refine Prod.ext ?_ ?_
    exacts [ConcreteCategory.congr_hom (K.presheaf.map_id n) x.1,
      ConcreteCategory.congr_hom (L.presheaf.map_id n) x.2]
  map_comp {m n l} f g := AddCommGrpCat.ext fun (x : K.obj m × L.obj m) => by
    refine Prod.ext ?_ ?_
    exacts [ConcreteCategory.congr_hom (K.presheaf.map_comp f g) x.1,
      ConcreteCategory.congr_hom (L.presheaf.map_comp f g) x.2]

noncomputable instance (n : SimplexCategoryᵒᵖ) :
    Module ((A ⋙ forget₂ CommRingCat RingCat).obj n) ((prodGroup K L).obj n) :=
  inferInstanceAs (Module ((A ⋙ forget₂ CommRingCat RingCat).obj n) (K.obj n × L.obj n))

/-- The simplicial module of pairs. -/
noncomputable def prodModule : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.ofPresheaf (prodGroup K L) fun _ _ f r m =>
    Prod.ext (K.map_smul f r m.1) (L.map_smul f r m.2)

variable {K L}

/-- The differential of the cone of a map. -/
noncomputable def coneMap (g : K ⟶ L) (d : K ⟶ K) (d' : L ⟶ L) :
    prodModule K L ⟶ prodModule K L :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom
        ((-(d.app n).hom.toAddMonoidHom.comp (AddMonoidHom.fst (K.obj n) (L.obj n))).prod
          ((g.app n).hom.toAddMonoidHom.comp (AddMonoidHom.fst (K.obj n) (L.obj n)) +
            (d'.app n).hom.toAddMonoidHom.comp (AddMonoidHom.snd (K.obj n) (L.obj n))))
      naturality := fun n l f => AddCommGrpCat.ext fun x => Prod.ext
        ((congrArg Neg.neg (PresheafOfModules.naturality_apply d f x.1)).trans
          (map_neg (K.presheaf.map f).hom _).symm)
        ((congrArg₂ (· + ·) (PresheafOfModules.naturality_apply g f x.1)
          (PresheafOfModules.naturality_apply d' f x.2)).trans
            (map_add (L.presheaf.map f).hom _ _).symm) }
    fun n r x => Prod.ext
      ((congrArg Neg.neg ((d.app n).hom.map_smul r x.1)).trans (smul_neg r _).symm)
      ((congrArg₂ (· + ·) ((g.app n).hom.map_smul r x.1) ((d'.app n).hom.map_smul r x.2)).trans
        (smul_add r _ _).symm)

theorem coneMap_app (g : K ⟶ L) (d : K ⟶ K) (d' : L ⟶ L) (n : SimplexCategoryᵒᵖ)
    (x : K.obj n) (y : L.obj n) :
    (coneMap g d d').app n (x, y) = (-d.app n x, g.app n x + d'.app n y) := rfl

/-- The sign on the cone. -/
noncomputable def coneSign (e : K ⟶ K) (e' : L ⟶ L) : prodModule K L ⟶ prodModule K L :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom
        ((-(e.app n).hom.toAddMonoidHom.comp (AddMonoidHom.fst (K.obj n) (L.obj n))).prod
          ((e'.app n).hom.toAddMonoidHom.comp (AddMonoidHom.snd (K.obj n) (L.obj n))))
      naturality := fun n l f => AddCommGrpCat.ext fun x => Prod.ext
        ((congrArg Neg.neg (PresheafOfModules.naturality_apply e f x.1)).trans
          (map_neg (K.presheaf.map f).hom _).symm)
        (PresheafOfModules.naturality_apply e' f x.2) }
    fun n r x => Prod.ext
      ((congrArg Neg.neg ((e.app n).hom.map_smul r x.1)).trans (smul_neg r _).symm)
      ((e'.app n).hom.map_smul r x.2)

theorem coneSign_app (e : K ⟶ K) (e' : L ⟶ L) (n : SimplexCategoryᵒᵖ) (x : K.obj n)
    (y : L.obj n) : (coneSign e e').app n (x, y) = (-e.app n x, e'.app n y) := rfl

theorem coneMap_comp_self (g : K ⟶ L) (d : K ⟶ K) (d' : L ⟶ L) (hd : d ≫ d = 0)
    (hd' : d' ≫ d' = 0) (hg : d ≫ g = g ≫ d') : coneMap g d d' ≫ coneMap g d d' = 0 := by
  refine PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x, y⟩ := x
  change (coneMap g d d').app n ((coneMap g d d').app n (x, y)) = (0 : K.obj n × L.obj n)
  rw [coneMap_app, coneMap_app]
  have h₁ : d.app n (d.app n x) = 0 := congrArg (fun f : K ⟶ K => f.app n x) hd
  have h₂ : d'.app n (d'.app n y) = 0 := congrArg (fun f : L ⟶ L => f.app n y) hd'
  have h₃ : g.app n (d.app n x) = d'.app n (g.app n x) :=
    congrArg (fun f : K ⟶ L => f.app n x) hg
  refine Prod.ext ?_ ?_
  · simp only [map_neg, h₁, neg_zero]
    rfl
  · simp only [map_neg, map_add, h₂, h₃, add_zero, neg_add_cancel]
    rfl

theorem coneSign_comp_self (e : K ⟶ K) (e' : L ⟶ L) (he : e ≫ e = 𝟙 K) (he' : e' ≫ e' = 𝟙 L) :
    coneSign e e' ≫ coneSign e e' = 𝟙 _ := by
  refine PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x, y⟩ := x
  change (coneSign e e').app n ((coneSign e e').app n (x, y)) = (x, y)
  rw [coneSign_app, coneSign_app, map_neg, neg_neg]
  exact Prod.ext (congrArg (fun f : K ⟶ K => f.app n x) he)
    (congrArg (fun f : L ⟶ L => f.app n y) he')

theorem coneSign_comp_coneMap (g : K ⟶ L) (d : K ⟶ K) (d' : L ⟶ L) (e : K ⟶ K) (e' : L ⟶ L)
    (he : e ≫ d = -(d ≫ e)) (he' : e' ≫ d' = -(d' ≫ e')) (hg : e ≫ g = g ≫ e') :
    coneSign e e' ≫ coneMap g d d' = -(coneMap g d d' ≫ coneSign e e') := by
  refine PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x, y⟩ := x
  change (coneMap g d d').app n ((coneSign e e').app n (x, y)) =
    -((coneSign e e').app n ((coneMap g d d').app n (x, y)))
  rw [coneSign_app, coneMap_app, coneMap_app, coneSign_app]
  have h₁ : d.app n (e.app n x) = -e.app n (d.app n x) :=
    congrArg (fun f : K ⟶ K => f.app n x) he
  have h₂ : d'.app n (e'.app n y) = -e'.app n (d'.app n y) :=
    congrArg (fun f : L ⟶ L => f.app n y) he'
  have h₃ : g.app n (e.app n x) = e'.app n (g.app n x) :=
    congrArg (fun f : K ⟶ L => f.app n x) hg
  refine Prod.ext ?_ ?_
  · simp only [map_neg, h₁, neg_neg]
    rfl
  · simp only [map_neg, map_add, h₂, h₃]
    exact (neg_add _ _).symm

/-- A map of abelian groups with differentials is bijective on homology. -/
def IsHomologyEquiv {U V : Type u} [AddCommGroup U] [AddCommGroup V] (D : U →+ U) (D' : V →+ V)
    (G : U →+ V) : Prop :=
  (∀ y, D' y = 0 → ∃ x, D x = 0 ∧ ∃ z, D' z = G x - y) ∧
    ∀ x, D x = 0 → (∃ z, D' z = G x) → ∃ w, D w = x

/-- A map is bijective on the homology of the totalizations. -/
abbrev IsTotalEquiv (g : K ⟶ L) (d : K ⟶ K) (d' : L ⟶ L) : Prop :=
  IsHomologyEquiv (totalMap K d) (totalMap L d') (totalHom K g)

section Homology

variable {U V W : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] {DU : U →+ U}
  {DV : V →+ V} {DW : W →+ W} {G : U →+ V} {G' : V →+ W}

/-- Maps bijective on homology compose. -/
theorem IsHomologyEquiv.comp (hG : ∀ x, G (DU x) = DV (G x)) (hG' : ∀ x, G' (DV x) = DW (G' x))
    (h : IsHomologyEquiv DU DV G) (h' : IsHomologyEquiv DV DW G') :
    IsHomologyEquiv DU DW (G'.comp G) := by
  refine ⟨fun y hy => ?_, fun x hx ⟨z, hz⟩ => ?_⟩
  · obtain ⟨v, hv, z', hz'⟩ := h'.1 y hy
    obtain ⟨x, hx, z, hz⟩ := h.1 v hv
    refine ⟨x, hx, z' + G' z, ?_⟩
    rw [map_add, ← hG', hz, map_sub, hz', AddMonoidHom.comp_apply]
    abel
  · refine h.2 x hx (h'.2 (G x) ?_ ⟨z, hz⟩)
    rw [← hG, hx, map_zero]

/-- A bijective map commuting with the differentials is bijective on homology. -/
theorem IsHomologyEquiv.of_bijective (hG : ∀ x, G (DU x) = DV (G x))
    (hb : Function.Bijective G) : IsHomologyEquiv DU DV G := by
  refine ⟨fun y hy => ?_, fun x _ ⟨z, hz⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := hb.2 y
    exact ⟨x, hb.1 (by rw [hG, hy, map_zero]), 0, by rw [map_zero, sub_self]⟩
  · obtain ⟨w, rfl⟩ := hb.2 z
    exact ⟨w, hb.1 (by rw [hG, hz])⟩

end Homology

variable (K L) in
/-- The totalization of pairs, as pairs of totalizations, the first with the sign of the level. -/
noncomputable def splitTotal : (⨁ p : ℕ, (prodModule K L).obj (op ⦋p⦌)) →+
    (⨁ p : ℕ, K.obj (op ⦋p⦌)) × ⨁ p : ℕ, L.obj (op ⦋p⦌) :=
  (DirectSum.map fun p => ((-1 : ℤ) ^ p) • AddMonoidHom.fst (K.obj (op ⦋p⦌)) (L.obj (op ⦋p⦌))).prod
    (DirectSum.map fun p => AddMonoidHom.snd (K.obj (op ⦋p⦌)) (L.obj (op ⦋p⦌)))

theorem splitTotal_fst (x : ⨁ p : ℕ, (prodModule K L).obj (op ⦋p⦌)) (p : ℕ) :
    (splitTotal K L x).1 p = ((-1 : ℤ) ^ p) • (x p).1 := by
  rfl

theorem splitTotal_snd (x : ⨁ p : ℕ, (prodModule K L).obj (op ⦋p⦌)) (p : ℕ) :
    (splitTotal K L x).2 p = (x p).2 := by
  rfl

theorem splitTotal_bijective : Function.Bijective (splitTotal K L) := by
  constructor
  · intro x y h
    refine DFinsupp.ext fun p => ?_
    have h₁ := congrArg (fun z => z.1 p) h
    have h₂ := congrArg (fun z => z.2 p) h
    simp only [splitTotal_fst, splitTotal_snd] at h₁ h₂
    have h₁' := congrArg (((-1 : ℤ) ^ p) • ·) h₁
    simp only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h₁'
    exact Prod.ext h₁' h₂
  · rintro ⟨u, v⟩
    refine ⟨(DirectSum.map fun p =>
      ((-1 : ℤ) ^ p) • AddMonoidHom.inl (K.obj (op ⦋p⦌)) (L.obj (op ⦋p⦌))) u +
      (DirectSum.map fun p => AddMonoidHom.inr (K.obj (op ⦋p⦌)) (L.obj (op ⦋p⦌))) v, ?_⟩
    refine Prod.ext (DFinsupp.ext fun p => ?_) (DFinsupp.ext fun p => ?_)
    · change ((-1 : ℤ) ^ p) • (((-1 : ℤ) ^ p) • u p + 0) = u p
      rw [add_zero, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    · change ((-1 : ℤ) ^ p) • (0 : L.obj (op ⦋p⦌)) + v p = v p
      rw [smul_zero, zero_add]

theorem faceSum_fst (p : ℕ) (x : (prodModule K L).obj (op ⦋p + 1⦌)) :
    (faceSum (prodModule K L) p x).1 = faceSum K p x.1 := by
  rw [faceSum_apply, faceSum_apply]
  exact (map_sum (AddMonoidHom.fst (K.obj (op ⦋p⦌)) (L.obj (op ⦋p⦌))) _ _)

theorem faceSum_snd (p : ℕ) (x : (prodModule K L).obj (op ⦋p + 1⦌)) :
    (faceSum (prodModule K L) p x).2 = faceSum L p x.2 := by
  rw [faceSum_apply, faceSum_apply]
  exact (map_sum (AddMonoidHom.snd (K.obj (op ⦋p⦌)) (L.obj (op ⦋p⦌))) _ _)

/-- In split coordinates the total differential of the cone is that of the cone of
totalizations. -/
theorem splitTotal_totalMap (g : K ⟶ L) (d : K ⟶ K) (d' : L ⟶ L)
    (x : ⨁ p : ℕ, (prodModule K L).obj (op ⦋p⦌)) :
    splitTotal K L (totalMap (prodModule K L) (coneMap g d d') x) =
      (-totalMap K d (splitTotal K L x).1,
        totalHom K g (splitTotal K L x).1 + totalMap L d' (splitTotal K L x).2) := by
  refine Prod.ext (DFinsupp.ext fun p => ?_) (DFinsupp.ext fun p => ?_)
  · change _ = -totalMap K d (splitTotal K L x).1 p
    rw [splitTotal_fst, totalMap_apply, totalMap_apply, splitTotal_fst, splitTotal_fst]
    change ((-1 : ℤ) ^ p) • (((-1 : ℤ) ^ p) • -d.app _ (x p).1 +
      (faceSum (prodModule K L) p (x (p + 1))).1) = _
    simp only [faceSum_fst, map_zsmul, smul_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_smul, pow_succ, neg_smul, neg_add, neg_neg, mul_neg, mul_one, map_neg]
  · change _ = totalHom K g (splitTotal K L x).1 p + totalMap L d' (splitTotal K L x).2 p
    rw [splitTotal_snd, totalMap_apply, totalMap_apply, totalHom_apply, splitTotal_fst,
      splitTotal_snd, splitTotal_snd]
    change ((-1 : ℤ) ^ p) • (g.app _ (x p).1 + d'.app _ (x p).2) +
      (faceSum (prodModule K L) p (x (p + 1))).2 = _
    simp only [faceSum_snd, map_zsmul, smul_add]
    abel

/-- **The cone criterion.** -/
theorem exact_totalMap_coneMap_iff (g : K ⟶ L) (d : K ⟶ K) (d' : L ⟶ L) (hd : d ≫ d = 0)
    (hd' : d' ≫ d' = 0) (hg : d ≫ g = g ≫ d') :
    Function.Exact (totalMap _ (coneMap g d d')) (totalMap _ (coneMap g d d')) ↔
      IsTotalEquiv g d d' := by
  let T := totalMap _ (coneMap g d d')
  let σ := Equiv.ofBijective (splitTotal K L) splitTotal_bijective
  have hσ : ∀ x, σ (T x) = (-totalMap K d (σ x).1, totalHom K g (σ x).1 + totalMap L d' (σ x).2) :=
    splitTotal_totalMap g d d'
  have hσ₀ : ∀ x, T x = 0 ↔ σ (T x) = 0 := fun x =>
    ⟨fun h => (congrArg σ h).trans (map_zero (splitTotal K L)),
      fun h => σ.injective (h.trans (map_zero (splitTotal K L)).symm)⟩
  constructor
  · intro hT
    refine ⟨fun y hy => ?_, fun x hx ⟨z, hz⟩ => ?_⟩
    · obtain ⟨w, hw⟩ := (hT (σ.symm (0, y))).1 ((hσ₀ _).2 (by
        rw [hσ, Equiv.apply_symm_apply]
        simp [hy]))
      have h := congrArg σ hw
      rw [Equiv.apply_symm_apply, hσ, Prod.mk.injEq, neg_eq_zero] at h
      refine ⟨(σ w).1, h.1, -(σ w).2, ?_⟩
      rw [map_neg, ← h.2]
      abel
    · obtain ⟨w, hw⟩ := (hT (σ.symm (x, -z))).1 ((hσ₀ _).2 (by
        rw [hσ, Equiv.apply_symm_apply]
        simp [hx, hz]))
      have h := congrArg σ hw
      rw [Equiv.apply_symm_apply, hσ, Prod.mk.injEq] at h
      exact ⟨-(σ w).1, by rw [map_neg]; exact h.1⟩
  · rintro ⟨hsurj, hinj⟩ x
    refine ⟨fun hx => ?_, ?_⟩
    · have h := (hσ₀ x).1 hx
      rw [hσ, Prod.mk_eq_zero, neg_eq_zero] at h
      obtain ⟨w, hw⟩ := hinj _ h.1 ⟨-(σ x).2, by rw [map_neg, eq_comm, eq_neg_iff_add_eq_zero, h.2]⟩
      have hy : totalMap L d' ((σ x).2 + totalHom K g w) = 0 := by
        rw [map_add, ← totalHom_totalMap K g d d' hg, hw, add_comm, h.2]
      obtain ⟨u, hu, z, hz⟩ := hsurj _ hy
      refine ⟨σ.symm (u - w, -z), σ.injective ?_⟩
      change σ (T _) = σ x
      rw [hσ, Equiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · simp [map_sub, hu, hw]
      · simp only [map_neg, hz, map_sub]
        abel
    · rintro ⟨w, rfl⟩
      exact totalMap_totalMap _ _ (coneMap_comp_self g d d' hd hd' hg) w

end SimplicialDifferential
