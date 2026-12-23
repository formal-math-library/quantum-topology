import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.CellsOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingCylinder

/-!
# Weak equivalences over the simplices of a base

A map over `X` is a weak equivalence as soon as its pullback to every simplex of `X` is one.  A
monomorphism is one because maps into Kan complexes extend simplex by simplex, and the mapping
cylinder reduces the general case to it.

## Main results

* `Canon.IsWeakEquivalence.of_overSimplex`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {A B C X : SSet.{u}}

/-- The map of pullbacks to a simplex of the base given by a map over the base. -/
noncomputable def overSimplexMap (f : C ⟶ B) (π : B ⟶ X) {m : SimplexCategoryᵒᵖ} (t : X.obj m) :
    (overSimplex (f ≫ π) t : SSet.{u}) ⟶ (overSimplex π t : SSet.{u}) :=
  Subcomplex.lift ((overSimplex (f ≫ π) t).ι ≫ _ ◁ f) (by
    rintro l - ⟨z, rfl⟩
    exact z.2)

end SSet

namespace Canon.IsWeakEquivalence

variable {B C X : SSet.{u}}

/-- A map which is a weak equivalence on the pullbacks to all simplices is one on the parts over
the union of some faces of a simplex. -/
private theorem fromPreimage_faces (f : C ⟶ B) (π : B ⟶ X)
    (h : ∀ {n : ℕ} (t : X _⦋n⦌), IsWeakEquivalence (SSet.overSimplexMap f π t))
    {n : ℕ} (t : X _⦋n⦌) (𝒮 : Finset (Finset (Fin (n + 1)))) :
    IsWeakEquivalence (SSet.Subcomplex.fromPreimage
      ((⨆ S ∈ 𝒮, SSet.stdSimplex.face S).preimage ((SSet.overSimplex π t).ι ≫ fst _ _))
      (SSet.overSimplexMap f π t)) := by
  classical
  let q := (SSet.overSimplex π t).ι ≫ fst _ _
  let P : (Δ[n] : SSet.{u}).Subcomplex → Prop := fun A ↦
    IsWeakEquivalence ((A.preimage q).fromPreimage (SSet.overSimplexMap f π t))
  change P _
  have hbot : P ⊥ := by
    have : IsIso (((⊥ : (Δ[n] : SSet.{u}).Subcomplex).preimage q).fromPreimage
        (SSet.overSimplexMap f π t)) := by
      have : ∀ l, IsIso ((((⊥ : (Δ[n] : SSet.{u}).Subcomplex).preimage q).fromPreimage
          (SSet.overSimplexMap f π t)).app l) := fun l ↦
        (isIso_iff_bijective _).2 ⟨fun x ↦ x.2.elim, fun x ↦ x.2.elim⟩
      exact NatIso.isIso_of_isIso_app _
    exact .of_isIso _
  have hface : ∀ S, P (SSet.stdSimplex.face S) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [SSet.stdSimplex.face_empty]
      exact hbot
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hS.card_pos).symm⟩
    let e : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk (S.orderEmbOfFin hm).toOrderHom
    have : Mono e := SimplexCategory.mono_iff_injective.2 (S.orderEmbOfFin hm).injective
    let t' : X _⦋m⦌ := X.map e.op t
    let push : ∀ {D : SSet.{u}} (ρ : D ⟶ X),
        (SSet.overSimplex ρ t' : SSet.{u}) ⟶ (SSet.overSimplex ρ t : SSet.{u}) := fun {D} ρ ↦
      SSet.Subcomplex.lift ((SSet.overSimplex ρ t').ι ≫ SSet.stdSimplex.map e ▷ D) (by
        rintro l - ⟨z, rfl⟩
        refine Eq.trans ?_ z.2
        exact (X.map_comp_apply e.op (SSet.stdSimplex.objEquiv z.1.1).op t))
    let T := (SSet.stdSimplex.face S).preimage q
    let toC : (SSet.overSimplex (f ≫ π) t' : SSet.{u}) ⟶
        ((T.preimage (SSet.overSimplexMap f π t)) : SSet.{u}) :=
      SSet.Subcomplex.lift (push (f ≫ π)) (by
        rintro l - ⟨z, rfl⟩
        intro i hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.orderEmbOfFin_mem _ hm _)
    let toB : (SSet.overSimplex π t' : SSet.{u}) ⟶ (T : SSet.{u}) :=
      SSet.Subcomplex.lift (push π) (by
        rintro l - ⟨z, rfl⟩
        intro i hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.orderEmbOfFin_mem _ hm _)
    have hfac : ∀ {l} (p : (Δ[n] : SSet.{u}).obj l),
        p ∈ (SSet.stdSimplex.face.{u} S).obj l →
          ∃ p' : (Δ[m] : SSet.{u}).obj l,
            ((SSet.stdSimplex.map e : (Δ[m] : SSet.{u}) ⟶ Δ[n]).app l p') = p := by
      intro l p hp
      have hr : ∀ i, (SSet.stdSimplex.objEquiv p).toOrderHom i ∈ S := fun i ↦
        hp (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      let r : l.unop ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
        { toFun := fun i ↦ (S.orderIsoOfFin hm).symm ⟨_, hr i⟩
          monotone' := fun i j hij ↦ (S.orderIsoOfFin hm).symm.monotone
            ((SSet.stdSimplex.objEquiv p).toOrderHom.monotone hij) }
      refine ⟨SSet.stdSimplex.objEquiv.symm r, SSet.stdSimplex.objEquiv.injective ?_⟩
      ext i : 3
      exact congrArg Subtype.val ((S.orderIsoOfFin hm).apply_symm_apply ⟨_, hr i⟩)
    have hinj : ∀ l, Function.Injective
        ((SSet.stdSimplex.map e : (Δ[m] : SSet.{u}) ⟶ Δ[n]).app l) := fun l a b hab ↦
      SSet.stdSimplex.objEquiv.injective ((cancel_mono e).1
        (congrArg SSet.stdSimplex.objEquiv hab :))
    have key : ∀ {D : SSet.{u}} (ρ : D ⟶ X) {l} (z : (SSet.overSimplex ρ t : SSet.{u}).obj l),
        z.1.1 ∈ (SSet.stdSimplex.face.{u} S).obj l → ∃ w, (push ρ).app l w = z := by
      rintro D ρ l ⟨⟨p, d⟩, hz⟩ hp
      obtain ⟨p', rfl⟩ := hfac p hp
      refine ⟨⟨(p', d), ?_⟩, rfl⟩
      have hz' : X.map (e.op ≫ (SSet.stdSimplex.objEquiv p').op) t = ρ.app l d := hz
      exact (X.map_comp_apply e.op (SSet.stdSimplex.objEquiv p').op t).symm.trans hz'
    have hpush : ∀ {D : SSet.{u}} (ρ : D ⟶ X) l, Function.Injective ((push ρ).app l) :=
      fun {D} ρ l a b hab ↦ Subtype.ext (Prod.ext
        (hinj l (congrArg (fun z ↦ z.1.1) hab :)) (congrArg (fun z ↦ z.1.2) hab :))
    have : IsIso toC := by
      have : ∀ l, IsIso (toC.app l) := fun l ↦ (isIso_iff_bijective _).2
        ⟨fun a b hab ↦ hpush (f ≫ π) l (congrArg Subtype.val hab :),
          fun z ↦ (key (f ≫ π) z.1 z.2).imp fun _ hw ↦ Subtype.ext hw⟩
      exact NatIso.isIso_of_isIso_app _
    have : IsIso toB := by
      have : ∀ l, IsIso (toB.app l) := fun l ↦ (isIso_iff_bijective _).2
        ⟨fun a b hab ↦ hpush π l (congrArg Subtype.val hab :),
          fun z ↦ (key π z.1 z.2).imp fun _ hw ↦ Subtype.ext hw⟩
      exact NatIso.isIso_of_isIso_app _
    refine (comp_iff_right (of_isIso toC)).1 ?_
    have w : toC ≫ T.fromPreimage (SSet.overSimplexMap f π t) =
        SSet.overSimplexMap f π t' ≫ toB := rfl
    rw [w]
    exact (h t').comp (of_isIso toB)
  -- unions of faces, by induction on their size
  suffices ∀ k, ∀ 𝒯 : Finset (Finset (Fin (n + 1))), (∀ S ∈ 𝒯, S.card ≤ k) →
      P (⨆ S ∈ 𝒯, SSet.stdSimplex.face S) from
    this (n + 1) 𝒮 fun S _ ↦ S.card_le_univ.trans_eq (Fintype.card_fin _)
  intro k
  induction k with
  | zero =>
    intro 𝒯 h𝒯
    refine (congrArg P (le_bot_iff.1 (iSup₂_le fun S hS ↦ ?_))).mpr hbot
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 (h𝒯 S hS)), SSet.stdSimplex.face_empty]
  | succ k ih =>
    intro 𝒯
    induction 𝒯 using Finset.induction with
    | empty => exact fun _ ↦ (congrArg P (by simp)).mpr hbot
    | insert S 𝒯 hS ih𝒯 =>
      intro h𝒯
      have hle := fun T hT ↦ h𝒯 T (Finset.mem_insert_of_mem hT)
      rw [Finset.iSup_insert]
      by_cases hsub : ∃ T ∈ 𝒯, S ⊆ T
      · obtain ⟨T, hT, hST⟩ := hsub
        rw [sup_eq_right.2 (((SSet.stdSimplex.face_le_face_iff S T).2 hST).trans
          (le_iSup₂ (f := fun S (_ : S ∈ 𝒯) ↦ SSet.stdSimplex.face.{u} S) T hT))]
        exact ih𝒯 hle
      let F : (Δ[n] : SSet.{u}).Subcomplex := SSet.stdSimplex.face S
      let U : (Δ[n] : SSet.{u}).Subcomplex := ⨆ T ∈ 𝒯, SSet.stdSimplex.face T
      have hI : F ⊓ U = ⨆ T ∈ 𝒯.image (S ∩ ·), SSet.stdSimplex.face.{u} T := by
        refine Subfunctor.ext (funext fun l ↦ Set.ext fun p ↦ ?_)
        simp [F, U, SSet.stdSimplex.face_obj, Finset.subset_inter_iff]
      have hcard : ∀ T ∈ 𝒯.image (S ∩ ·), T.card ≤ k := by
        intro T hT
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hT
        have hlt : S ∩ R ⊂ S := Finset.ssubset_iff_subset_ne.2
          ⟨Finset.inter_subset_left, fun e ↦ hsub ⟨R, hR, Finset.inter_eq_left.1 e⟩⟩
        have := Finset.card_lt_card hlt
        have := h𝒯 S (Finset.mem_insert_self _ _)
        omega
      have h1 : IsWeakEquivalence ((F.preimage q ⊓ U.preimage q).fromPreimage
          (SSet.overSimplexMap f π t)) := by
        have e : F.preimage q ⊓ U.preimage q = (F ⊓ U).preimage q := rfl
        rw [e, hI]
        exact ih _ hcard
      change IsWeakEquivalence _
      have e : (F ⊔ U).preimage q = F.preimage q ⊔ U.preimage q := rfl
      rw [e]
      exact fromPreimage_sup (hface S) (ih𝒯 hle) h1

/-- A monomorphism over a base is a weak equivalence if it is one over every simplex. -/
theorem of_overSimplex_of_mono (j : C ⟶ B) [Mono j] (π : B ⟶ X)
    (h : ∀ {n : ℕ} (t : X _⦋n⦌), IsWeakEquivalence (SSet.overSimplexMap j π t)) :
    IsWeakEquivalence j := by
  let A := SSet.Subcomplex.range j
  suffices IsWeakEquivalence A.ι by
    rw [← Subfunctor.toRange_ι j]
    exact (of_isIso _).comp this
  refine of_extension_unionProd fun Z V _ V' f' ↦ ?_
  refine SSet.exists_extension_of_overSimplex (fst _ _ ≫ π) f' fun {n} t g _ ↦ ?_
  let W := SSet.overSimplex π t
  let q := W.ι ≫ fst _ _
  let fa := SSet.overSimplexMap j π t
  let D₁ : (W : SSet.{u}).Subcomplex := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).preimage q
  let D₂ : (W : SSet.{u}).Subcomplex := A.preimage (W.ι ≫ snd _ _)
  have hfa : ∀ l, Function.Injective (fa.app l) := fun l a b hab ↦ Subtype.ext (Prod.ext
    (congrArg (fun z ↦ z.1.1) hab :)
    ((mono_iff_injective (j.app l)).1 inferInstance (congrArg (fun z ↦ z.1.2) hab :)))
  have hD₂ : ∀ {l} (z : (W : SSet.{u}).obj l), z ∈ D₂.obj l → ∃ w, fa.app l w = z := by
    rintro l ⟨⟨p, b⟩, hz⟩ ⟨c, hc⟩
    subst hc
    exact ⟨⟨(p, c), hz⟩, rfl⟩
  have hiso : ∀ S : (W : SSet.{u}).Subcomplex, S ≤ D₂ → IsWeakEquivalence (S.fromPreimage fa) := by
    intro S hS
    have : ∀ l, IsIso ((S.fromPreimage fa).app l) := fun l ↦ (isIso_iff_bijective _).2
      ⟨fun a b hab ↦ Subtype.ext (hfa l (congrArg Subtype.val hab :)), fun z ↦ by
        obtain ⟨w, hw⟩ := hD₂ z.1 (hS l z.2)
        exact ⟨⟨w, (congrArg (· ∈ S.obj l) hw).mpr z.2⟩, Subtype.ext hw⟩⟩
    have : IsIso (S.fromPreimage fa) := NatIso.isIso_of_isIso_app _
    exact of_isIso _
  have hbd : IsWeakEquivalence (D₁.fromPreimage fa) := by
    have e : (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) =
        ⨆ S ∈ Finset.univ.image (fun i ↦ ({i} : Finset (Fin (n + 1)))ᶜ),
          SSet.stdSimplex.face S := by
      rw [SSet.boundary_eq_iSup, Finset.iSup_finset_image]
      simp
    change IsWeakEquivalence (SSet.Subcomplex.fromPreimage
      ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).preimage q) fa)
    rw [e]
    exact fromPreimage_faces j π h t _
  have hsup := fromPreimage_sup hbd (hiso D₂ le_rfl) (hiso (D₁ ⊓ D₂) inf_le_right)
  have hincl : IsWeakEquivalence (D₁ ⊔ D₂).ι := by
    have htop : (D₁ ⊔ D₂).preimage fa = ⊤ := by
      refine top_unique fun l w _ ↦ Or.inr ?_
      exact ⟨w.1.2, rfl⟩
    have hι : IsWeakEquivalence ((D₁ ⊔ D₂).preimage fa).ι := by
      rw [htop]
      exact of_isIso (SSet.Subcomplex.topIso _).hom
    refine (comp_iff_right hsup).1 ?_
    rw [SSet.Subcomplex.fromPreimage_ι]
    exact hι.comp (h t)
  -- the part over which the map is given
  let O := SSet.overSimplex (fst B V ≫ π) t
  let part : ((D₁ ⊔ D₂).unionProd V' : SSet.{u}) ⟶
      (SSet.overPart (fst B V ≫ π) (A.unionProd V') t : SSet.{u}) :=
    SSet.Subcomplex.lift
      (lift ((_ : SSet.Subcomplex _).ι ≫ fst _ _ ≫ W.ι ≫ fst _ _)
        (lift ((_ : SSet.Subcomplex _).ι ≫ fst _ _ ≫ W.ι ≫ snd _ _)
          ((_ : SSet.Subcomplex _).ι ≫ snd _ _))) (by
      rintro l - ⟨⟨⟨w, v⟩, hz⟩, rfl⟩
      refine ⟨w.2, ?_⟩
      rcases hz with ⟨-, hv⟩ | ⟨hw | hw, -⟩
      exacts [Or.inl ⟨trivial, Or.inl ⟨trivial, hv⟩⟩, Or.inr ⟨hw, trivial⟩,
        Or.inl ⟨trivial, Or.inr ⟨hw, trivial⟩⟩])
  obtain ⟨G, hG⟩ := exists_extension_unionProd hincl V' (part ≫ g)
  let r : (O : SSet.{u}) ⟶ (W : SSet.{u}) ⊗ V :=
    lift (SSet.Subcomplex.lift (lift (O.ι ≫ fst _ _) (O.ι ≫ snd _ _ ≫ fst _ _)) (by
      rintro l - ⟨z, rfl⟩
      exact z.2)) (O.ι ≫ snd _ _ ≫ snd _ _)
  refine ⟨r ≫ G, SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨p, b, v⟩, hz⟩ ↦ ?_⟩
  have hz' : ((⟨(p, b), hz.1⟩, v) : ((W : SSet.{u}) ⊗ V).obj l) ∈
      ((D₁ ⊔ D₂).unionProd V').obj l := by
    rcases hz.2 with ⟨-, ⟨-, hv⟩ | ⟨hb, -⟩⟩ | ⟨hp, -⟩
    exacts [Or.inl ⟨trivial, hv⟩, Or.inr ⟨Or.inr hb, trivial⟩, Or.inr ⟨Or.inl hp, trivial⟩]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hG l) ⟨_, hz'⟩

/-- **Weak equivalences over the simplices of a base.** A map over `X` whose pullbacks to all
simplices of `X` are weak equivalences is a weak equivalence. -/
theorem of_overSimplex (f : C ⟶ B) (π : B ⟶ X)
    (h : ∀ {n : ℕ} (t : X _⦋n⦌), IsWeakEquivalence (SSet.overSimplexMap f π t)) :
    IsWeakEquivalence f := by
  let M := SSet.mappingCylinder_o f
  let r : (M : SSet.{u}) ⟶ B := M.ι ≫ snd _ _
  suffices IsWeakEquivalence (SSet.mappingCylinder_o.start f) by
    rw [← SSet.mappingCylinder_o.start_comp f]
    exact this.comp (SSet.mappingCylinder_o.isWeakEquivalence_snd f)
  refine of_overSimplex_of_mono _ (r ≫ π) fun {n} t ↦ ?_
  let O := SSet.overSimplex (r ≫ π) t
  let W := SSet.overSimplex π t
  let top' : (W : SSet.{u}) ⟶ (O : SSet.{u}) :=
    SSet.Subcomplex.lift (W.ι ≫ _ ◁ SSet.mappingCylinder_o.top f) (by
      rintro l - ⟨z, rfl⟩
      exact z.2)
  let H : (O : SSet.{u}) ⊗ Δ[1] ⟶ (O : SSet.{u}) :=
    SSet.Subcomplex.lift (lift (fst _ _ ≫ O.ι ≫ fst _ _)
      ((O.ι ≫ snd _ _) ▷ Δ[1] ≫ SSet.mappingCylinder_o.push f)) (by
      rintro l - ⟨z, rfl⟩
      exact z.1.2)
  have hH : H ≫ O.ι = lift (fst _ _ ≫ O.ι ≫ fst _ _)
      ((O.ι ≫ snd _ _) ▷ Δ[1] ≫ SSet.mappingCylinder_o.push f) := SSet.Subcomplex.lift_ι _ _
  have h0 : SSet.ι₀ ≫ H = 𝟙 _ := by
    rw [← cancel_mono O.ι, Category.assoc, hH, CartesianMonoidalCategory.comp_lift,
      SSet.ι₀_comp_assoc, SSet.mappingCylinder_o.ι₀_push, Category.comp_id,
      SSet.ι₀_fst_assoc, Category.id_comp]
    ext1 <;> simp [M]
  have h1 : SSet.ι₁ ≫ H = SSet.overSimplexMap r π t ≫ top' := by
    have e : (SSet.overSimplexMap r π t ≫ top') ≫ O.ι =
        O.ι ≫ _ ◁ r ≫ _ ◁ SSet.mappingCylinder_o.top f := rfl
    rw [← cancel_mono O.ι, e, Category.assoc, hH, CartesianMonoidalCategory.comp_lift,
      SSet.ι₁_comp_assoc, SSet.mappingCylinder_o.ι₁_push, SSet.ι₁_fst_assoc]
    ext1 <;> simp [r, M]
  have hr : IsWeakEquivalence (SSet.overSimplexMap r π t) :=
    .of_isHomotopic (g := top') (.symm (.of_homotopy H h0 h1)) (.of_eq rfl)
  exact (comp_iff_left hr).1 (h t)

end Canon.IsWeakEquivalence
