import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Attach

/-!
# Attaching cylinders with two ends

Let the new part of a subdiagram at an index be mapped to by cylinders, and meet the smaller
subdiagram in two disjoint parts: one, `A`, which includes in the new part by a weak equivalence,
and one, `E`, onto which one end of the cylinders maps by a weak equivalence while the other end
includes in the cylinders by one.  Then the smaller subdiagram with the cylinders attached is weakly
equivalent to the larger one: nothing is asked of the map of the first end into `A`.

## Main results

* `Canon.IsWeakEquivalence.desc_twoEnds`: the statement for simplicial sets.
* `CobordismLow.Local.Sub.isWeakEquivalence_attachComparison_of_twoEnds`: for subdiagrams.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace Canon.IsWeakEquivalence

variable {P X : SSet.{0}} (f : P ⟶ X) {A E Z : X.Subcomplex}

/-- The two parts of the ends with the cylinders attached, compared with the whole. -/
noncomputable def twoEndsDesc (hle : A ⊔ E ≤ Z) :
    pushout (CategoryTheory.Subfunctor.fromPreimage (A ⊔ E) f)
      (SSet.Subcomplex.homOfLE
        (show (A ⊔ E).preimage f ≤ Z.preimage f from fun _ _ hx ↦ hle _ hx)) ⟶
        (Z : SSet.{0}) :=
  pushout.desc (SSet.Subcomplex.homOfLE hle) (CategoryTheory.Subfunctor.fromPreimage Z f) rfl

variable {f}

variable (f) in
/-- Over the empty part lies nothing. -/
theorem isIso_fromPreimage_bot :
    IsIso (CategoryTheory.Subfunctor.fromPreimage (⊥ : X.Subcomplex) f) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun _ ↦ (isIso_iff_bijective _).2
    ⟨fun x ↦ False.elim x.2, fun x ↦ False.elim x.2⟩

variable (f) in
/-- The preimage of the union of two disjoint parts is their pushout. -/
theorem isPushout_preimage_sup (hAE : A ⊓ E = ⊥) :
    IsPushout
      (SSet.Subcomplex.homOfLE
        (show (⊥ : X.Subcomplex).preimage f ≤ A.preimage f from fun _ _ hx ↦ False.elim hx))
      (SSet.Subcomplex.homOfLE
        (show (⊥ : X.Subcomplex).preimage f ≤ E.preimage f from fun _ _ hx ↦ False.elim hx))
      (SSet.Subcomplex.homOfLE
        (show A.preimage f ≤ (A ⊔ E).preimage f from fun _ _ hx ↦ Or.inl hx))
      (SSet.Subcomplex.homOfLE
        (show E.preimage f ≤ (A ⊔ E).preimage f from fun _ _ hx ↦ Or.inr hx)) :=
  SSet.Subcomplex.BicartSq.isPushout
    ⟨rfl, (congrArg (fun S : X.Subcomplex ↦ S.preimage f) hAE :)⟩

/-- The union of two disjoint parts, the second replaced by a weakly equivalent one. -/
theorem desc_disjoint {Q : SSet.{0}} (hAE : A ⊓ E = ⊥)
    (v : ((⊥ : X.Subcomplex) : SSet.{0}) ⟶ Q) {g : Q ⟶ (E : SSet.{0})} (hg : IsWeakEquivalence g)
    (w : SSet.Subcomplex.homOfLE (bot_le : (⊥ : X.Subcomplex) ≤ A) ≫
        SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ E) =
      v ≫ g ≫ SSet.Subcomplex.homOfLE (le_sup_right : E ≤ A ⊔ E)) :
    IsWeakEquivalence (pushout.desc _ _ w) := by
  have sq : IsPushout (SSet.Subcomplex.homOfLE (bot_le : (⊥ : X.Subcomplex) ≤ A))
      (SSet.Subcomplex.homOfLE (bot_le : (⊥ : X.Subcomplex) ≤ E))
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ E))
      (SSet.Subcomplex.homOfLE (le_sup_right : E ≤ A ⊔ E)) :=
    SSet.Subcomplex.BicartSq.isPushout ⟨rfl, hAE⟩
  refine of_isPushout_map (IsPushout.of_hasPushout _ v) sq (a := 𝟙 _) (b := 𝟙 _) (c := g)
    (by simp) (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ False.elim x.2)
    ?_ ?_ (.of_isIso _) (.of_isIso _) hg
  · exact (pushout.inl_desc _ _ _).trans (Category.id_comp _).symm
  · exact pushout.inr_desc _ _ _

/-- **Two ends.** The ends with the cylinders attached are weakly equivalent to the whole when
one part includes by a weak equivalence, so does its end, and the other end maps onto the other
part by one. -/
theorem desc_twoEnds (hAE : A ⊓ E = ⊥) (hle : A ⊔ E ≤ Z)
    (hA : IsWeakEquivalence (SSet.Subcomplex.homOfLE (le_sup_left.trans hle : A ≤ Z)))
    (h₀ : IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show A.preimage f ≤ Z.preimage f from fun _ _ hx ↦ hle _ (Or.inl hx))))
    (h₁ : IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage E f)) :
    IsWeakEquivalence (twoEndsDesc f hle) := by
  let fA := CategoryTheory.Subfunctor.fromPreimage A f
  let fE := CategoryTheory.Subfunctor.fromPreimage E f
  let P₀ := (A ⊔ E).preimage f
  let fAE : (P₀ : SSet.{0}) ⟶ ((A ⊔ E : X.Subcomplex) : SSet.{0}) :=
    CategoryTheory.Subfunctor.fromPreimage (A ⊔ E) f
  let i : (P₀ : SSet.{0}) ⟶ (Z.preimage f : SSet.{0}) := SSet.Subcomplex.homOfLE fun _ _ hx ↦
    hle _ hx
  let bot : (((⊥ : X.Subcomplex).preimage f : P.Subcomplex) : SSet.{0}) ⟶
      ((⊥ : X.Subcomplex) : SSet.{0}) := CategoryTheory.Subfunctor.fromPreimage ⊥ f
  have hbot : IsIso bot := isIso_fromPreimage_bot f
  -- the ends and the first part, with the second end kept
  let u : ((⊥ : X.Subcomplex) : SSet.{0}) ⟶ (A : SSet.{0}) := SSet.Subcomplex.homOfLE bot_le
  let v : ((⊥ : X.Subcomplex) : SSet.{0}) ⟶ (E.preimage f : SSet.{0}) :=
    inv bot ≫ SSet.Subcomplex.homOfLE fun _ _ hx ↦ False.elim hx
  let c : pushout u v ⟶ ((A ⊔ E : X.Subcomplex) : SSet.{0}) :=
    pushout.desc (SSet.Subcomplex.homOfLE le_sup_left) (fE ≫ SSet.Subcomplex.homOfLE le_sup_right)
      (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ False.elim x.2)
  have hc : IsWeakEquivalence c := desc_disjoint hAE v h₁ _
  have sqP := isPushout_preimage_sup f hAE
  let q : (P₀ : SSet.{0}) ⟶ pushout u v :=
    sqP.desc (fA ≫ pushout.inl u v) (pushout.inr u v)
      (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ False.elim x.2)
  have hq : q ≫ c = fAE := by
    refine sqP.hom_ext ?_ ?_
    · exact (sqP.inl_desc_assoc _ _ _ c).trans
        ((congrArg (fA ≫ ·) (pushout.inl_desc _ _ _)).trans rfl)
    · exact (sqP.inr_desc_assoc _ _ _ c).trans ((pushout.inr_desc _ _ _).trans rfl)
  -- its first square is a pushout
  have sqA : IsPushout (SSet.Subcomplex.homOfLE
      (show A.preimage f ≤ P₀ from fun _ _ hx ↦ Or.inl hx)) fA q (pushout.inl u v) := by
    refine IsPushout.of_top ?_ (sqP.inl_desc _ _ _) sqP.flip
    rw [sqP.inr_desc]
    have hu : SSet.Subcomplex.homOfLE (show (⊥ : X.Subcomplex).preimage f ≤ A.preimage f from
        fun _ _ hx ↦ False.elim hx) ≫ fA = bot ≫ u := rfl
    rw [hu]
    exact (IsPushout.of_hasPushout u v).flip.of_iso (asIso bot).symm (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp [v]) (by simp) (by simp) (by simp)
  have sqQ := sqA.paste_horiz (IsPushout.of_hasPushout q i).flip
  have : Mono i := inferInstanceAs (Mono (SSet.Subcomplex.homOfLE
    (show P₀ ≤ Z.preimage f from fun _ _ hx ↦ hle _ hx)))
  have hinl : IsWeakEquivalence (pushout.inl u v ≫ pushout.inl q i) :=
    haveI : Mono (SSet.Subcomplex.homOfLE
        (show A.preimage f ≤ P₀ from fun _ _ hx ↦ Or.inl hx) ≫ i) :=
      mono_comp _ _
    of_isPushout sqQ.flip h₀
  let g : pushout q i ⟶ pushout fAE i :=
    pushout.map q i fAE i c (𝟙 _) (𝟙 _) (hq.trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hg : IsWeakEquivalence g :=
    of_isPushout_map (IsPushout.of_hasPushout q i).flip (IsPushout.of_hasPushout fAE i).flip
      (a := 𝟙 _) (b := 𝟙 _) (c := c) ((Category.comp_id _).trans (Category.id_comp _).symm)
      (hq.trans (Category.id_comp _).symm) (pushout.inr_desc _ _ _) (pushout.inl_desc _ _ _)
      (.of_isIso (𝟙 (P₀ : SSet.{0}))) (.of_isIso (𝟙 (Z.preimage f : SSet.{0}))) hc
  have e : (pushout.inl u v ≫ pushout.inl q i) ≫ g ≫ twoEndsDesc f hle =
      SSet.Subcomplex.homOfLE (le_sup_left.trans hle) := by
    have hw : pushout.inl q i ≫ g ≫ twoEndsDesc f hle = c ≫ SSet.Subcomplex.homOfLE hle :=
      ((pushout.inl_desc_assoc _ _ _ _).trans (Category.assoc _ _ _)).trans
        (congrArg (c ≫ ·) (show pushout.inl fAE i ≫ twoEndsDesc f hle =
          SSet.Subcomplex.homOfLE hle from pushout.inl_desc _ _ _))
    refine (Category.assoc _ _ _).trans ((congrArg (pushout.inl u v ≫ ·) hw).trans ?_)
    exact (pushout.inl_desc_assoc _ _ _ _).trans rfl
  exact (comp_iff_right hg).1 ((comp_iff_right hinl).1 (e ▸ hA))

end Canon.IsWeakEquivalence

namespace CobordismLow.Local.Sub

variable {N : ℕ} {F P : Diagram N} (φ : P ⟶ F) {V W : Sub F} (hVW : V ≤ W)
  (hφ : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : (P.obj d).obj l),
    W.Mem ((φ.app d).app l z))

/-- **Attaching by cylinders with two ends.** When at an index the larger subdiagram is the smaller
one and a part which meets it in two disjoint parts as above, the comparison with the cobase
change is a weak equivalence there. -/
theorem isWeakEquivalence_attachComparison_of_twoEnds (d : Index N)
    {A E Z : (F.obj d).Subcomplex} (hAE : A ⊓ E = ⊥) (hmeet : A ⊔ E = Z ⊓ V.set d)
    (hcov : Z ⊔ V.set d = W.set d)
    (hcell : ∀ {l : SimplexCategoryᵒᵖ} (z : (P.obj d).obj l),
      (φ.app d).app l z ∈ Z.obj l ∨ V.Mem ((φ.app d).app l z))
    (hA : Canon.IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (show A ≤ Z from (le_sup_left.trans hmeet.le).trans inf_le_left)))
    (h₀ : Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show A.preimage (φ.app d) ≤ Z.preimage (φ.app d) from
        fun _ _ hx ↦ ((hmeet.le _ (Or.inl hx) : _)).1)))
    (h₁ : Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage E (φ.app d))) :
    Canon.IsWeakEquivalence ((attachComparison φ hVW hφ).app d) := by
  have hle : A ⊔ E ≤ Z := hmeet.le.trans inf_le_left
  let a := lift ((preimage φ V).ι ≫ φ) V fun z ↦ z.2
  let b := (preimage φ V).ι
  let f := φ.app d
  let i : ((A ⊔ E).preimage f : SSet.{0}) ⟶ (Z.preimage f : SSet.{0}) :=
    SSet.Subcomplex.homOfLE fun _ _ hx ↦ hle _ hx
  have sqP : IsPushout i
      (SSet.Subcomplex.homOfLE (show (A ⊔ E).preimage f ≤ (preimage φ V).set d from
        fun _ _ hx ↦ (hmeet.le _ hx).2))
      (Z.preimage f).ι (b.app d) := by
    have hinf : Z.preimage f ⊓ (preimage φ V).set d = (A ⊔ E).preimage f := by
      rw [hmeet]; rfl
    have hsup : Z.preimage f ⊔ (preimage φ V).set d = ⊤ := top_le_iff.1 fun l z _ ↦ hcell z
    exact (SSet.Subcomplex.BicartSq.isPushout ⟨hsup, hinf⟩).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (SSet.Subcomplex.topIso _) rfl rfl rfl rfl
  have sqQ := sqP.paste_vert ((IsPushout.of_hasPushout a b).map ((evaluation _ _).obj d)).flip
  let fAE : ((A ⊔ E).preimage f : SSet.{0}) ⟶ ((A ⊔ E : (F.obj d).Subcomplex) : SSet.{0}) :=
    CategoryTheory.Subfunctor.fromPreimage (A ⊔ E) f
  let k : ((A ⊔ E : (F.obj d).Subcomplex) : SSet.{0}) ⟶ (V.set d : SSet.{0}) :=
    SSet.Subcomplex.homOfLE (hmeet.le.trans inf_le_right)
  have hk : SSet.Subcomplex.homOfLE (show (A ⊔ E).preimage f ≤ (preimage φ V).set d from
      fun _ _ hx ↦ (hmeet.le _ hx).2) ≫ a.app d = fAE ≫ k := rfl
  -- the attachment factors through the two ends with the cylinders
  let il : (V.set d : SSet.{0}) ⟶ (pushout a b).obj d := (pushout.inl a b).app d
  let ir : (Z.preimage f : SSet.{0}) ⟶ (pushout a b).obj d :=
    (Z.preimage f).ι ≫ (pushout.inr a b).app d
  have hw : fAE ≫ k ≫ il = i ≫ ir :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ il) hk.symm)).trans sqQ.w.symm
  have sqN : IsPushout k (pushout.inl fAE i) il (pushout.desc (k ≫ il) ir hw) := by
    refine IsPushout.of_left (?_ : IsPushout (fAE ≫ k) i _ _) (pushout.inl_desc _ _ _).symm
      (IsPushout.of_hasPushout fAE i)
    rw [show pushout.inr fAE i ≫ pushout.desc (k ≫ il) ir hw = ir from pushout.inr_desc _ _ _]
    exact hk ▸ sqQ.flip
  have sqW : IsPushout k (SSet.Subcomplex.homOfLE hle) ((Sub.homOfLE hVW).app d)
      (SSet.Subcomplex.homOfLE (show Z ≤ W.set d from hcov ▸ le_sup_left)) :=
    (SSet.Subcomplex.BicartSq.isPushout ⟨hcov, hmeet.symm⟩).flip
  have hκ := Canon.IsWeakEquivalence.desc_twoEnds (f := f) hAE hle hA h₀ h₁
  have : Mono k := inferInstanceAs
    (Mono (SSet.Subcomplex.homOfLE (hmeet.le.trans inf_le_right : A ⊔ E ≤ V.set d)))
  have hl : il ≫ (attachComparison φ hVW hφ).app d = (Sub.homOfLE hVW).app d :=
    congrArg (fun t ↦ NatTrans.app t d) (pushout.inl_desc (Sub.homOfLE hVW) _ _)
  have hr : (pushout.inr a b).app d ≫ (attachComparison φ hVW hφ).app d =
      (lift φ W hφ).app d :=
    congrArg (fun t ↦ NatTrans.app t d) (pushout.inr_desc (Sub.homOfLE hVW) _ _)
  refine Canon.IsWeakEquivalence.of_isPushout_map sqN sqW (a := 𝟙 _) (b := 𝟙 _)
    (c := Canon.IsWeakEquivalence.twoEndsDesc f hle)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((pushout.inl_desc _ _ _).trans (Category.id_comp _).symm) (hl.trans (Category.id_comp _).symm)
    (pushout.hom_ext ?_ ?_) (.of_isIso (𝟙 _)) (.of_isIso (𝟙 _)) hκ
  · refine ((pushout.inl_desc_assoc _ _ _ _).trans (Category.assoc _ _ _)).trans ?_
    refine (congrArg (k ≫ ·) hl).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) (show
      pushout.inl fAE i ≫ Canon.IsWeakEquivalence.twoEndsDesc f hle =
      SSet.Subcomplex.homOfLE hle from pushout.inl_desc _ _ _)).trans rfl
  · refine ((pushout.inr_desc_assoc _ _ _ _).trans (Category.assoc _ _ _)).trans ?_
    refine (congrArg ((Z.preimage f).ι ≫ ·) hr).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) (show
      pushout.inr fAE i ≫ Canon.IsWeakEquivalence.twoEndsDesc f hle =
      CategoryTheory.Subfunctor.fromPreimage Z f from pushout.inr_desc _ _ _)).trans rfl

end CobordismLow.Local.Sub
