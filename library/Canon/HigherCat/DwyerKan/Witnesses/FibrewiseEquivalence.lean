import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.KanPairExtension
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Fibrewise weak homotopy equivalences of Kan fibrations

A Kan fibration between Kan complexes that is a weak homotopy equivalence solves every lifting
problem against an inclusion of simplicial sets. From this a map of Kan fibrations over a common
base is a weak homotopy equivalence as soon as it is one on the fibre over one point of each
path component of the base: a lifting problem against `∂Δ[m] ⟶ Δ[m]` is moved, by covering a
contraction of the simplex and a path in the base, into a single fibre.

## Main statements

* `HigherCat.exists_lift_of_fibration_of_isWeakEquivalence`
* `HigherCat.isWeakEquivalence_of_isWeakEquivalence_fibres`
* `HigherCat.isWeakEquivalence_hoPullback_map_of_fibres`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {X Y E E' B D : SSet.{u}}

/-- Maps into a Kan complex with the same homotopy class are homotopic by one homotopy. -/
theorem nonempty_homotopy_of_homotopyClass_mk_eq [SSet.KanComplex Y] {f g : X ⟶ Y}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) : Nonempty (SSet.Homotopy f g) := by
  rw [HomotopyClass.mk_eq_mk_iff] at h
  induction h with
  | rel _ _ h => exact h
  | refl _ => exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  | symm _ _ _ ih => exact SSet.KanHomotopy.homotopy_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact SSet.KanHomotopy.homotopy_trans ih₁ ih₂

/-- The inclusion of an end of the cylinder is natural. -/
theorem comp_lift_id_const_whiskerRight (f : X ⟶ Y) (i : Fin 2) :
    lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ f ▷ Δ[1] =
      f ≫ lift (𝟙 Y) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := by
  ext : 1 <;> simp [SSet.comp_const]

/-- Covering homotopies relative to a simplicial subset: a homotopy in the base of a Kan
fibration, a lift of it on a simplicial subset and a lift of one end extend to a lift of the
homotopy. -/
theorem exists_lift_cylinder {p : E ⟶ B} [Fibration p] (S : D.Subcomplex) (i : Fin 2) (ℓ : D ⟶ E)
    (hS : (S : SSet.{u}) ⊗ Δ[1] ⟶ E) (hD : D ⊗ Δ[1] ⟶ B)
    (e : S.ι ≫ ℓ = lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ hS)
    (eℓ : ℓ ≫ p = lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ hD)
    (eS : hS ≫ p = S.ι ▷ Δ[1] ≫ hD) :
    ∃ G : D ⊗ Δ[1] ⟶ E, G ≫ p = hD ∧
      lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G = ℓ ∧
      S.ι ▷ Δ[1] ≫ G = hS := by
  obtain ⟨c, hc⟩ := exists_comp_hornOne_ι_eq_const D i
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) S.ι (Λ[1, i].ι)
  have hlp : HasLiftingProperty sq₁₂.ι p :=
    SSet.anodyneExtensions_pushoutObjObjι sq₁₂ (SSet.anodyneExtensions.horn_ι i) _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  let top : sq₁₂.pt ⟶ E := sq₁₂.isPushout.desc (fst D _ ≫ ℓ) hS (by
    change S.ι ▷ _ ≫ fst D _ ≫ ℓ = (S : SSet.{u}) ◁ Λ[1, i].ι ≫ hS
    rw [← fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι, Category.assoc, ← e,
      whiskerRight_fst_assoc])
  have hinl : sq₁₂.inl ≫ top = fst D _ ≫ ℓ := sq₁₂.isPushout.inl_desc _ _ _
  have hinr : sq₁₂.inr ≫ top = hS := sq₁₂.isPushout.inr_desc _ _ _
  have comm : CommSq top sq₁₂.ι p hD := by
    refine ⟨sq₁₂.hom_ext ?_ ?_⟩
    · rw [reassoc_of% hinl, eℓ, sq₁₂.inl_ι_assoc]
      change _ = D ◁ Λ[1, i].ι ≫ _
      rw [← fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι, Category.assoc]
    · rw [reassoc_of% hinr, eS, sq₁₂.inr_ι_assoc]
      rfl
  have hl : sq₁₂.ι ≫ comm.lift = top := comm.fac_left
  refine ⟨comm.lift, comm.fac_right, ?_, ?_⟩
  · have h : lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 D) c ≫ sq₁₂.inl ≫ sq₁₂.ι := by
      rw [sq₁₂.inl_ι]
      change _ = _ ≫ D ◁ Λ[1, i].ι
      ext : 1
      · simp
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc, hc]
    rw [h, Category.assoc, Category.assoc, hl, hinl, lift_fst_assoc, Category.id_comp]
  · have h : S.ι ▷ Δ[1] = sq₁₂.inr ≫ sq₁₂.ι := by
      rw [sq₁₂.inr_ι]
      rfl
    rw [h, Category.assoc, hl, hinr]

/-- Covering homotopies: a homotopy in the base of a Kan fibration lifts from a lift of one of its
ends. -/
theorem exists_lift_homotopy (p : E ⟶ B) [Fibration p] (i : Fin 2) (ℓ : D ⟶ E)
    (hD : D ⊗ Δ[1] ⟶ B)
    (eℓ : ℓ ≫ p = lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ hD) :
    ∃ G : D ⊗ Δ[1] ⟶ E, G ≫ p = hD ∧
      lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G = ℓ := by
  let h0 : ((⊥ : D.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ E :=
    { app := fun n => ↾fun x => x.1.2.elim
      naturality := fun _ _ _ => by ext x; exact x.1.2.elim }
  obtain ⟨G, hG, hGi, -⟩ := exists_lift_cylinder (p := p) (⊥ : D.Subcomplex) i ℓ h0 hD
    (SSet.Subcomplex.isInitialBot.hom_ext _ _) eℓ (by ext n x; exact x.1.2.elim)
  exact ⟨G, hG, hGi⟩

/-- A Kan fibration between Kan complexes that is a weak homotopy equivalence solves every
lifting problem against the inclusion of a simplicial subset. -/
theorem exists_lift_of_fibration_of_isWeakEquivalence [SSet.KanComplex E] [SSet.KanComplex B]
    {p : E ⟶ B} [Fibration p] (hp : IsWeakEquivalence p) (S : D.Subcomplex)
    (a : (S : SSet.{u}) ⟶ E) (b : D ⟶ B) (w : a ≫ p = S.ι ≫ b) :
    ∃ d : D ⟶ E, S.ι ≫ d = a ∧ d ≫ p = b := by
  obtain ⟨c, hpc, hcp⟩ := hp.exists_homotopyInverse
  obtain ⟨H⟩ := nonempty_homotopy_of_homotopyClass_mk_eq hpc.symm
  obtain ⟨K⟩ := nonempty_homotopy_of_homotopyClass_mk_eq hcp.symm
  obtain ⟨y, β, hy, hβ₀, hβS, hβ₁⟩ := InfinityCat.exists_extension_of_homotopyEquiv p c H.h H.h₀
    H.h₁ K.h K.h₀ K.h₁ S a b (fst _ _ ≫ a ≫ p) (by simp [w]) (by simp)
  obtain ⟨G, hG, hG₁, hGS⟩ := exists_lift_cylinder (p := p) S 1 y (fst _ _ ≫ a) β
    (by rw [hy, lift_fst_assoc, Category.id_comp]) hβ₁.symm (by rw [hβS, Category.assoc])
  refine ⟨lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ G, ?_, ?_⟩
  · rw [← Category.assoc, ← comp_lift_id_const_whiskerRight, Category.assoc, hGS, lift_fst_assoc,
      Category.id_comp]
  · rw [Category.assoc, hG]
    exact hβ₀

/-- A simplex deforms onto its initial vertex. -/
theorem exists_simplex_deformation (m : ℕ) :
    ∃ C : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[m],
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ C =
          SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ∧
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ C = 𝟙 _ := by
  refine ⟨{ app := fun k => ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun a => if (SSet.stdSimplex.objEquiv x.2).toOrderHom a = (0 : Fin 2) then 0 else
        (SSet.stdSimplex.objEquiv x.1).toOrderHom a, fun a a' h => ?_⟩)
            naturality := fun k k' θ => by ext x; rfl }, ?_, ?_⟩
  · have h₁ := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h
    have h₂ := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h
    dsimp only
    split_ifs with ha ha'
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (le_antisymm (le_of_le_of_eq h₂ ‹_›) (Fin.zero_le _)) ha
    · exact h₁
  · ext k x
    induction k using Opposite.rec with | _ k => ?_
    induction k using SimplexCategory.rec with | _ k => ?_
    ext a
    rfl
  · ext k x
    induction k using Opposite.rec with | _ k => ?_
    induction k using SimplexCategory.rec with | _ k => ?_
    ext a
    rfl

/-- A map of Kan fibrations over a Kan complex that is a Kan fibration is a weak homotopy
equivalence when, in each path component of the base, it is one on the fibre over some point. -/
theorem isWeakEquivalence_of_fibration_of_fibres [SSet.KanComplex B] {Ψ : E ⟶ E'} [Fibration Ψ]
    (q : E' ⟶ B) [Fibration q]
    (h : ∀ x : B _⦋0⦌, ∃ x₀ : B _⦋0⦌, SSet.π₀.mk x = SSet.π₀.mk x₀ ∧
      IsWeakEquivalence (pullback.map (Ψ ≫ q) (SSet.const (X := Δ[0]) x₀) q (SSet.const x₀) Ψ
        (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp))) :
    IsWeakEquivalence Ψ := by
  refine isWeakEquivalence_of_rlp_boundary_ι ?_
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {a b} sq => ?_⟩
  have move : ∀ (a : (∂Δ[m] : SSet.{u}) ⟶ E) (b : Δ[m] ⟶ E')
      (_ : a ≫ Ψ = (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ b) (i i' : Fin 2)
      (H : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ B),
      b ≫ q = lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H →
      ∃ (a' : (∂Δ[m] : SSet.{u}) ⟶ E) (b' : Δ[m] ⟶ E'),
        a' ≫ Ψ = (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ b' ∧
        b' ≫ q = lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i')) ≫ H ∧
        ((∃ d' : Δ[m] ⟶ E, (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ d' = a' ∧ d' ≫ Ψ = b') →
          ∃ d : Δ[m] ⟶ E, (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ d = a ∧ d ≫ Ψ = b) := by
    intro a b w i i' H hH
    obtain ⟨GB, hGB, hGBi⟩ := exists_lift_homotopy q i b H hH
    obtain ⟨GS, hGS, hGSi⟩ := exists_lift_homotopy Ψ i a
      ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ GB)
      (by rw [reassoc_of% (comp_lift_id_const_whiskerRight), hGBi, w])
    refine ⟨lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i')) ≫ GS,
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i')) ≫ GB, ?_, ?_, ?_⟩
    · rw [Category.assoc, hGS, reassoc_of% (comp_lift_id_const_whiskerRight)]
    · rw [Category.assoc, hGB]
    · rintro ⟨d', hd', hd'Ψ⟩
      obtain ⟨G, hG, -, hGS'⟩ := exists_lift_cylinder (p := Ψ) _ i' d' GS GB hd' hd'Ψ hGS
      refine ⟨lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G, ?_, ?_⟩
      · rw [← Category.assoc, ← comp_lift_id_const_whiskerRight, Category.assoc, hGS', hGSi]
      · rw [Category.assoc, hG, hGBi]
  suffices ∃ d : Δ[m] ⟶ E, (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ d = a ∧ d ≫ Ψ = b by
    obtain ⟨d, hd, hdΨ⟩ := this
    exact ⟨⟨{ l := d, fac_left := hd, fac_right := hdΨ }⟩⟩
  obtain ⟨C, hC₀, hC₁⟩ := exists_simplex_deformation.{u} m
  obtain ⟨a₁, b₁, w₁, hb₁, k₁⟩ := move a b sq.w 1 0 (C ≫ b ≫ q)
    (by rw [reassoc_of% hC₁])
  refine k₁ ?_
  rw [reassoc_of% hC₀, ← Category.assoc, SSet.const_comp, SSet.const_comp] at hb₁
  obtain ⟨x₀, hx, hx₀⟩ := h (q.app _ (b.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hx
  obtain ⟨a₂, b₂, w₂, hb₂, k₂⟩ := move a₁ b₁ w₁ 0 1
    (snd _ _ ≫ SSet.yonedaEquiv.symm γ.edge) (by
      rw [lift_snd_assoc, hb₁]
      have e : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) =
          SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫
            (intervalVertex 0 : Δ[0] ⟶ Δ[1]) := (SSet.comp_const _ _).symm
      rw [e, Category.assoc, intervalVertex_zero_comp_edge, SSet.comp_const])
  refine k₂ ?_
  have e : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫
        (intervalVertex 1 : Δ[0] ⟶ Δ[1]) := (SSet.comp_const _ _).symm
  rw [lift_snd_assoc, e, Category.assoc, intervalVertex_one_comp_edge] at hb₂
  -- the problem now lies in the fibre over `x₀`
  let ψ := pullback.map (Ψ ≫ q) (SSet.const (X := Δ[0]) x₀) q (SSet.const x₀) Ψ (𝟙 _) (𝟙 _)
    (Category.comp_id _) (by simp)
  have hψf : ψ ≫ pullback.fst q (SSet.const x₀) = pullback.fst _ _ ≫ Ψ := pullback.lift_fst _ _ _
  have sqψ : IsPullback (pullback.fst (Ψ ≫ q) (SSet.const (X := Δ[0]) x₀)) ψ Ψ
      (pullback.fst q (SSet.const x₀)) := by
    refine IsPullback.of_bot ?_ hψf.symm (IsPullback.of_hasPullback q (SSet.const x₀))
    have hψs : ψ ≫ pullback.snd q (SSet.const x₀) = pullback.snd _ _ :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hψs]
    exact IsPullback.of_hasPullback _ _
  have : Fibration ψ := fibration_of_isPullback sqψ
  have := kanComplex_stdSimplex_zero.{u}
  have : Fibration (pullback.snd q (SSet.const (X := Δ[0]) x₀)) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.KanComplex (pullback q (SSet.const (X := Δ[0]) x₀)) :=
    isFibrant_of_fibration (pullback.snd _ _)
  have : SSet.KanComplex (pullback (Ψ ≫ q) (SSet.const (X := Δ[0]) x₀)) :=
    isFibrant_of_fibration ψ
  obtain ⟨d, hd, hdψ⟩ := exists_lift_of_fibration_of_isWeakEquivalence (p := ψ) hx₀
    (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex)
    (pullback.lift a₂ (SSet.stdSimplex.isTerminalObj₀.from _)
      (by rw [reassoc_of% w₂, hb₂, ← Category.assoc]; congr 1))
    (pullback.lift b₂ (SSet.stdSimplex.isTerminalObj₀.from _) hb₂)
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, hψf, pullback.lift_fst_assoc, w₂, Category.assoc, pullback.lift_fst]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨d ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [reassoc_of% hd, pullback.lift_fst]
  · rw [Category.assoc, ← hψf, reassoc_of% hdψ, pullback.lift_fst]

/-- A map between Kan fibrations over a common Kan complex is a weak homotopy equivalence when, in
each path component of the base, it is one on the fibre over some point. -/
theorem isWeakEquivalence_of_isWeakEquivalence_fibres [SSet.KanComplex E] [SSet.KanComplex E']
    [SSet.KanComplex B] {p : E ⟶ B} {q : E' ⟶ B} [Fibration p] [Fibration q] {v : E ⟶ E'}
    (hv : v ≫ q = p)
    (h : ∀ x : B _⦋0⦌, ∃ x₀ : B _⦋0⦌, SSet.π₀.mk x = SSet.π₀.mk x₀ ∧
      ∃ (F F' : SSet.{u}) (k : F ⟶ E) (r : F ⟶ Δ[0]) (k' : F' ⟶ E') (r' : F' ⟶ Δ[0])
        (ψ : F ⟶ F'), IsPullback k r p (SSet.const x₀) ∧ IsPullback k' r' q (SSet.const x₀) ∧
          ψ ≫ k' = k ≫ v ∧ IsWeakEquivalence ψ) :
    IsWeakEquivalence v := by
  subst hv
  have := fibration_hoPullback_snd v (𝟙 E')
  have := kanComplex_hoPullback v (𝟙 E')
  have := kanComplex_stdSimplex_zero.{u}
  have hj := isWeakEquivalence_hoPullback_lift_id v
  generalize hjdef : hoPullback.lift (a := 𝟙 E) (b := v) (f := v) (g := 𝟙 E') (by simp) = j at hj
  have hjΨ : j ≫ hoPullback.snd v (𝟙 E') = v := by rw [← hjdef, hoPullback.lift_snd]
  suffices IsWeakEquivalence (hoPullback.snd v (𝟙 E')) from hjΨ ▸ hj.comp this
  refine isWeakEquivalence_of_fibration_of_fibres q fun x => ?_
  obtain ⟨x₀, hx, F, F', k, r, k', r', ψ, sq, sq', w, hψ⟩ := h x
  refine ⟨x₀, hx, ?_⟩
  let φ : F ⟶ pullback (hoPullback.snd v (𝟙 E') ≫ q) (SSet.const (X := Δ[0]) x₀) :=
    pullback.lift (k ≫ j) r (by rw [Category.assoc, reassoc_of% hjΨ, sq.w])
  have hφ : IsWeakEquivalence φ :=
    isWeakEquivalence_of_isPullback_of_isPullback (p := hoPullback.snd v (𝟙 E') ≫ q) hj
      (by rw [← Category.assoc, hjΨ]) (IsPullback.of_hasPullback _ _) sq (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
  refine IsWeakEquivalence.of_comp_left hφ ?_
  have e : φ ≫ pullback.map (hoPullback.snd v (𝟙 E') ≫ q) (SSet.const (X := Δ[0]) x₀) q
      (SSet.const x₀) (hoPullback.snd v (𝟙 E')) (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp) =
        ψ ≫ sq'.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc, hjΨ,
        Category.assoc, sq'.isoPullback_hom_fst, w]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e]
  exact hψ.comp (isWeakEquivalence_of_isIso _)

/-- Homotopy fibres detect weak homotopy equivalences: if a map from `e : X ⟶ A` to `e' : X' ⟶ B`
over `g : A ⟶ B` induces weak homotopy equivalences of the homotopy fibres over one point of
each path component of `A`, it induces one from the path fibration of `e` to the base change
along `g` of that of `e'`. -/
theorem isWeakEquivalence_hoPullback_map_of_fibres {A X' : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex X'] [SSet.KanComplex A] [SSet.KanComplex B] {e : X ⟶ A} {e' : X' ⟶ B}
    {α : X ⟶ X'} {g : A ⟶ B} (w : e ≫ g = α ≫ e')
    (h : ∀ c : A _⦋0⦌, ∃ c₀ : A _⦋0⦌, SSet.π₀.mk c = SSet.π₀.mk c₀ ∧
      ∃ (b : Δ[0] ⟶ A) (b' : Δ[0] ⟶ B) (hb : b ≫ g = 𝟙 _ ≫ b'), b = SSet.const c₀ ∧
        IsWeakEquivalence (hoPullback.map α (𝟙 Δ[0]) g w hb)) :
    IsWeakEquivalence (hoPullback.map (f := e) (g := 𝟙 A) (f' := e') (g' := g) α (𝟙 A) g w
      rfl) := by
  have := fibration_hoPullback_snd e (𝟙 A)
  have := fibration_hoPullback_snd e' g
  have := kanComplex_hoPullback e (𝟙 A)
  have := kanComplex_hoPullback e' g
  refine isWeakEquivalence_of_isWeakEquivalence_fibres (p := hoPullback.snd e (𝟙 A))
    (q := hoPullback.snd e' g) (by rw [hoPullback.map_snd, Category.comp_id]) fun c => ?_
  obtain ⟨c₀, hc, b, b', hb, rfl, hψ⟩ := h c
  exact ⟨c₀, hc, _, _, _, _, _, _, _,
    isPullback_hoPullback_map_snd_of_eq (SSet.const c₀) e (𝟙 A) (g' := SSet.const c₀) (by simp),
    isPullback_hoPullback_map_snd_of_eq (SSet.const c₀) e' g (g' := b')
      (by rw [Category.comp_id, hb, Category.id_comp]),
    hoPullback.hom_ext (by simp) (by simp) (by simp), hψ⟩

end HigherCat
