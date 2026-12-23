/-
Left fibrations create the colimits of diagrams with an initial object.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Initial
import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Left fibrations create colimits of diagrams with an initial object

Let `U` be a left fibration and `K` have a strongly initial vertex `k₀`, so that `K` contracts
onto `k₀`.  A cylinder in the source of `U` may be given any other end over the same map that
agrees with the old one on a part onto which the cylinder's source contracts.  So a colimit
cocone of the target lifts to a cocone, and every cocone over a colimit cocone is one.

## Main results

* `InfinityCat.isColimitCocone_of_comp_leftFibration`
* `InfinityCat.hasColimitsOfShape_of_leftFibration`
* `InfinityCat.preservesColimitsOfShape_of_leftFibration`,
  `InfinityCat.preservesColimitsOfShape_of_square`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A A₀ K : SSet.{u}} {U : A ⟶ A₀}

/-- A cylinder over the base of a left fibration may be given another end, agreeing with the old
one on a part onto which its source contracts, without change on a smaller part. -/
theorem exists_cylinder_with_end (hU : IsCoCartesianFibration U)
    (hall : ∀ e, IsCoCartesianEdge U e) {Z : SSet.{u}} (L M : Z.Subcomplex) (hLM : L ≤ M)
    (c : Z ⊗ Δ[1] ⟶ Z) (r : Z ⟶ (M : SSet.{u})) (hc₀ : ι₀ ≫ c = r ≫ M.ι) (hc₁ : ι₁ ≫ c = 𝟙 Z)
    (hcM : ∀ d (l : Z.obj d) (t : (Δ[1] : SSet.{u}).obj d), l ∈ M.obj d → c.app d (l, t) ∈ M.obj d)
    (G : Z ⊗ Δ[1] ⟶ A) (e : Z ⟶ A) (heU : e ≫ U = ι₁ ≫ G ≫ U)
    (heM : M.ι ≫ ι₁ ≫ G = M.ι ≫ e) :
    ∃ G' : Z ⊗ Δ[1] ⟶ A, ι₀ ≫ G' = ι₀ ≫ G ∧ ι₁ ≫ G' = e ∧ G' ≫ U = G ≫ U ∧
      L.ι ▷ Δ[1] ≫ G' = L.ι ▷ Δ[1] ≫ G := by
  obtain ⟨h, hh₀, hh₁, hhU, hhM⟩ := exists_homotopy_of_contraction hU hall M c r hc₀ hc₁ hcM
    (g := ι₁ ≫ G) (g' := e) heM (by rw [Category.assoc, heU])
  let Φ : Z ⊗ Δ[2] ⟶ A := (Z ◁ stdSimplex.map (SimplexCategory.σ 1)) ≫ G
  let Ψ : Z ⊗ Δ[2] ⟶ A := (Z ◁ stdSimplex.map (SimplexCategory.σ 0)) ≫ h
  let P : (Z ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd _ _) ⊔
      L.preimage (fst _ _)
  let Q : (Z ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd _ _)
  let T : (Z ⊗ Δ[2]).Subcomplex := L.unionProd (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)
  have hT : T ≤ P ⊔ Q := fun d q hq => by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hq with hq | hq
    · rw [← horn₂₁.sq.sup_eq] at hq
      rcases hq with hq | hq
      · exact Or.inl (Or.inl hq)
      · exact Or.inr hq
    · exact Or.inl (Or.inr hq)
  have hh₀' : ∀ d (z : Z.obj d), h.app d (z, endSimplex d 0) = G.app d (z, endSimplex d 1) :=
    fun d z => congrArg (fun φ : Z ⟶ A => φ.app d z) hh₀
  have hσ₁ : ∀ d (w : (Δ[2] : SSet.{u}).obj d),
      w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
        (stdSimplex.map (SimplexCategory.σ 1) : (Δ[2] : SSet.{u}) ⟶ Δ[1]).app d w =
          endSimplex d 1 := by
    rintro ⟨⟨m⟩⟩ w hw
    refine stdSimplex.ext _ _ fun j => ?_
    change Fin.predAbove 1 (w j) = 1
    have key : ∀ i : Fin 3, i ∈ ({1, 2} : Finset (Fin 3)) → Fin.predAbove (1 : Fin 2) i = 1 := by
      decide
    exact key _ ((stdSimplex.mem_face_iff _ w).1 hw j)
  obtain ⟨f, hfP, hfQ⟩ := exists_glue P Q T hT (P.ι ≫ Φ) (Q.ι ≫ Ψ) (by
    rintro ⟨⟨m⟩⟩ ⟨z, w⟩ hP hQ
    change G.app _ (z, (stdSimplex.map (SimplexCategory.σ 1) : (Δ[2] : SSet.{u}) ⟶ Δ[1]).app _ w) =
      h.app _ (z, (stdSimplex.map (SimplexCategory.σ 0) : (Δ[2] : SSet.{u}) ⟶ Δ[1]).app _ w)
    rw [hσ₁ _ w hQ]
    rcases hP with hP | hP
    · refine (hh₀' _ z).symm.trans (congrArg (fun t => h.app _ (z, t)) ?_)
      refine stdSimplex.ext _ _ fun j => ?_
      change (0 : Fin 2) = Fin.predAbove 0 (w j)
      have key : ∀ i : Fin 3, i ∈ ({0, 1} : Finset (Fin 3)) → i ∈ ({1, 2} : Finset (Fin 3)) →
          (0 : Fin 2) = Fin.predAbove 0 i := by decide
      exact key _ ((stdSimplex.mem_face_iff _ w).1 hP j) ((stdSimplex.mem_face_iff _ w).1 hQ j)
    · exact (congrArg (fun φ : (M : SSet.{u}) ⊗ Δ[1] ⟶ A =>
        φ.app _ (⟨z, hLM _ hP⟩, _)) hhM).symm)
  have hfU : f ≫ U = T.ι ≫ Φ ≫ U := by
    ext d ⟨q, hq⟩
    rcases hT _ hq with hq' | hq'
    · exact congrArg (fun y => U.app d y) (hfP d q hq hq')
    · refine (congrArg (fun y => U.app d y) (hfQ d q hq hq')).trans ?_
      obtain ⟨z, w⟩ := q
      refine Eq.trans ?_ (congrArg (fun t => U.app d (G.app d (z, t))) (hσ₁ d w hq')).symm
      exact congrArg (fun φ : Z ⊗ Δ[1] ⟶ A₀ =>
        φ.app d (z, (stdSimplex.map (SimplexCategory.σ 0) : (Δ[2] : SSet.{u}) ⟶ Δ[1]).app d w)) hhU
  have := hU.1
  have : HasLiftingProperty T.ι U :=
    innerAnodyneExtensions_unionProd_ι L (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)
      (innerAnodyneExtensions.horn_ι (by decide) (by decide)) _ (mem_innerFibrations U)
  have sq : CommSq f T.ι U (Φ ≫ U) := ⟨hfU⟩
  have hF : ∀ d q (hq : q ∈ T.obj d), sq.lift.app d q = f.app d ⟨q, hq⟩ := fun d q hq =>
    congrArg (fun φ : (T : SSet.{u}) ⟶ A => φ.app d ⟨q, hq⟩) sq.fac_left
  let D : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.map (SimplexCategory.δ 1)
  have hD : ∀ d t, (stdSimplex.map (SimplexCategory.σ 1) : (Δ[2] : SSet.{u}) ⟶ Δ[1]).app d
      (D.app d t) = t := by
    rintro ⟨⟨m⟩⟩ t
    refine stdSimplex.ext _ _ fun j => ?_
    change Fin.predAbove 1 (Fin.succAbove 1 (t j)) = t j
    have key : ∀ i : Fin 2, Fin.predAbove (1 : Fin 2) (Fin.succAbove (1 : Fin 3) i) = i := by decide
    exact key _
  have hend₀ : ∀ d, D.app d (endSimplex d 0) ∈
      (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj d := by
    rintro ⟨⟨m⟩⟩
    have key : Fin.succAbove (1 : Fin 3) (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 3)) := by decide
    exact (stdSimplex.mem_face_iff _ _).2 fun j => key
  have hend₁ : ∀ d, D.app d (endSimplex d 1) ∈
      (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d := by
    rintro ⟨⟨m⟩⟩
    have key : Fin.succAbove (1 : Fin 3) (1 : Fin 2) ∈ ({1, 2} : Finset (Fin 3)) := by decide
    exact (stdSimplex.mem_face_iff _ _).2 fun j => key
  have hT₀ : ∀ d (z : Z.obj d), (z, D.app d (endSimplex d 0)) ∈ T.obj d := fun d z =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (horn₂₁.sq.le₂₄ _ (hend₀ d)))
  have hT₁ : ∀ d (z : Z.obj d), (z, D.app d (endSimplex d 1)) ∈ T.obj d := fun d z =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (horn₂₁.sq.le₃₄ _ (hend₁ d)))
  refine ⟨(Z ◁ D) ≫ sq.lift, ?_, ?_, ?_, ?_⟩
  · ext d z
    refine (hF d (z, D.app d (endSimplex d 0)) (hT₀ d z)).trans
      ((hfP d (z, D.app d (endSimplex d 0)) (hT₀ d z) (Or.inl (hend₀ d))).trans ?_)
    exact congrArg (fun t => G.app d (z, t)) (hD d _)
  · ext d z
    refine (hF d (z, D.app d (endSimplex d 1)) (hT₁ d z)).trans
      ((hfQ d (z, D.app d (endSimplex d 1)) (hT₁ d z) (hend₁ d)).trans ?_)
    refine Eq.trans (congrArg (fun t => h.app d (z, t)) ?_)
      (congrArg (fun φ : Z ⟶ A => φ.app d z) hh₁)
    obtain ⟨⟨m⟩⟩ := d
    refine stdSimplex.ext _ _ fun j => ?_
    rfl
  · rw [Category.assoc, sq.fac_right]
    ext d ⟨z, t⟩
    exact congrArg (fun y => U.app d (G.app d (z, y))) (hD d t)
  · ext d ⟨⟨z, hz⟩, t⟩
    refine (hF d (z, D.app d t) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz))).trans
      ((hfP d (z, D.app d t) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz))
        (Or.inr hz)).trans ?_)
    exact congrArg (fun y => G.app d (z, y)) (hD d t)

section

variable (hU : IsCoCartesianFibration U) (hall : ∀ e, IsCoCartesianEdge U e) {k₀ : K _⦋0⦌}
  (hk₀ : IsStronglyInitial k₀)

include hU hall hk₀

/-- A cocone whose image under a left fibration is a colimit cocone is one, if the indexing
simplicial set has a strongly initial vertex. -/
theorem isColimitCocone_of_comp_leftFibration {h : K ⊗ Δ[1] ⟶ A} {x : A _⦋0⦌}
    (hx : ι₁ ≫ h = const x) (hc : IsColimitCocone (h ≫ U) (U.app _ x)) :
    IsColimitCocone h x := by
  obtain ⟨hx', hinit⟩ := hc
  refine ⟨hx, fun n σ hσ => ?_⟩
  obtain ⟨c, hc₀, hc₁, hck⟩ := hk₀.exists_contraction_ofSimplex
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  obtain ⟨τ, hτ⟩ := hinit n (altSlice.lift G v h₀ h₁ ≫ altSlice.postcomp U (Category.assoc ι₀ h U))
    ((congrArg (fun y => (altSlice.postcomp U (Category.assoc ι₀ h U)).app _ y) hσ).trans
      (altSlice.postcomp_app_coconeVertex U h x hx hx'))
  obtain ⟨G₁, v₁, g₀, g₁, rfl⟩ := altSlice.exists_lift_eq τ
  rw [altSlice.comp_lift, altSlice.lift_postcomp] at hτ
  obtain ⟨hG₁, hv₁⟩ := altSlice.eq_of_lift_eq hτ
  let L : (K ⊗ Δ[n + 1]).Subcomplex := (∂Δ[n + 1] : SSet.Subcomplex _).preimage (snd K Δ[n + 1])
  let k : (L : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (L.ι ≫ fst _ _)
      ((∂Δ[n + 1] : SSet.Subcomplex _).fromPreimage (snd K Δ[n + 1]))
  obtain ⟨G', hG'₀, hG'U, hG'L⟩ := hU.exists_lift_cylinder hall L (fst _ _ ≫ ι₀ ≫ h) G₁
    (k ▷ Δ[1] ≫ G) (by rw [g₀, Category.assoc, Category.assoc])
    (by
      ext d ⟨z, t⟩
      exact (congrArg (fun φ : (K ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ A₀ =>
        φ.app d (k.app d z, t)) hG₁).symm)
    (by rw [ι₀_comp_assoc, h₀]; rfl)
  let M : (K ⊗ Δ[n + 1]).Subcomplex :=
    L ⊔ (Subcomplex.ofSimplex k₀).preimage (fst K Δ[n + 1])
  let cZ : (K ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ K ⊗ Δ[n + 1] :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ c)
      (fst _ _ ≫ snd _ _)
  let rZ : K ⊗ Δ[n + 1] ⟶ (M : SSet.{u}) :=
    Subcomplex.lift (CartesianMonoidalCategory.lift (const k₀) (snd _ _)) (by
      rintro d _ ⟨z, rfl⟩
      exact Or.inr ((Subcomplex.mem_ofSimplex_obj_iff k₀ _).2
        ⟨SimplexCategory.const _ _ 0, rfl⟩))
  let v' : Δ[n + 1] ⟶ A :=
    CartesianMonoidalCategory.lift (const k₀) (𝟙 _) ≫ ι₁ ≫ G'
  have hv'U : v' ≫ U = v₁ := by
    rw [Category.assoc, Category.assoc, hG'U, g₁, lift_snd_assoc, Category.id_comp]
  have hk : ∀ d (l : K.obj d), l ∈ (Subcomplex.ofSimplex k₀).obj d →
      l = (const k₀ : K ⟶ K).app d l := fun d l hl => by
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff k₀ l).1 hl
    obtain rfl := Subsingleton.elim f (SimplexCategory.const _ _ 0)
    exact hf.symm
  obtain ⟨G'', hG''₀, hG''₁, hG''U, hG''L⟩ := exists_cylinder_with_end hU hall L M le_sup_left
    cZ rZ
    (by
      ext d ⟨l, w⟩
      · exact congrArg (fun φ : K ⟶ K => φ.app d l) hc₀
      · rfl)
    (by
      ext d ⟨l, w⟩
      · exact congrArg (fun φ : K ⟶ K => φ.app d l) hc₁
      · rfl)
    (fun d l t hl => hl.imp id fun hl => by
      have h' := congrArg (fun φ : (Subcomplex.ofSimplex k₀ : SSet.{u}) ⊗ Δ[1] ⟶ K =>
        φ.app d (⟨l.1, hl⟩, t)) hck
      show c.app d (l.1, t) ∈ (Subcomplex.ofSimplex k₀).obj d
      exact Set.mem_of_eq_of_mem h' hl)
    G' (snd _ _ ≫ v') (by rw [Category.assoc, hv'U, hG'U, g₁])
    (by
      ext d ⟨⟨l, w⟩, hlw⟩
      rcases hlw with hw | hl
      · have hL : ∀ l', G'.app d ((l', w), endSimplex d 1) = v.app d ⟨w, hw⟩ := fun l' =>
          (congrArg (fun φ : (L : SSet.{u}) ⊗ Δ[1] ⟶ A =>
            φ.app d (⟨(l', w), hw⟩, endSimplex d 1)) hG'L).trans
            (congrArg (fun φ : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ A =>
              φ.app d (l', ⟨w, hw⟩)) h₁)
        exact (hL l).trans (hL _).symm
      · exact congrArg (fun y => G'.app d ((y, w), endSimplex d 1)) (hk d l hl))
  refine ⟨altSlice.lift G'' v' (by rw [hG''₀, hG'₀]) hG''₁, ?_⟩
  rw [altSlice.comp_lift]
  congr 1
  · ext d ⟨⟨l, w⟩, t⟩
    exact (congrArg (fun φ : (L : SSet.{u}) ⊗ Δ[1] ⟶ A =>
      φ.app d (⟨(l, w.1), w.2⟩, t)) (hG''L.trans hG'L))
  · ext d w
    exact (congrArg (fun φ : (L : SSet.{u}) ⊗ Δ[1] ⟶ A =>
      φ.app d (⟨((const k₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ K).app d w, w.1), w.2⟩, endSimplex d 1))
      hG'L).trans (congrArg (fun φ : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ A =>
        φ.app d ((const k₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ K).app d w, w)) h₁)

/-- The source of a left fibration has colimits of a shape with a strongly initial vertex as soon
as its target has them, and they lie over those. -/
theorem exists_isColimitCocone_lift (p : K ⟶ A) {h₀ : K ⊗ Δ[1] ⟶ A₀} {x₀ : A₀ _⦋0⦌}
    (hp : ι₀ ≫ h₀ = p ≫ U) (hc : IsColimitCocone h₀ x₀) :
    ∃ (h : K ⊗ Δ[1] ⟶ A) (x : A _⦋0⦌), ι₀ ≫ h = p ∧ h ≫ U = h₀ ∧ U.app _ x = x₀ ∧
      IsColimitCocone h x := by
  obtain ⟨c, hc₀, hc₁, hck⟩ := hk₀.exists_contraction_ofSimplex
  obtain ⟨G, hGU, hG₀, -⟩ := hU.exists_coCartesian_homotopy p h₀ hp
  let x : A _⦋0⦌ := (ι₁ ≫ G).app _ k₀
  have hι : (Subcomplex.ofSimplex k₀).ι = const k₀ := by
    ext d y
    exact congrArg Subtype.val (congrArg (fun φ => φ.app d y)
      (hom_ext_ofSimplex_vertex k₀ (𝟙 _) (const ⟨k₀, Subcomplex.mem_ofSimplex_obj k₀⟩)))
  have hx : U.app _ x = x₀ := by
    obtain ⟨hx₀, -⟩ := hc
    refine (congrArg (fun φ : K ⊗ Δ[1] ⟶ A₀ => (ι₁ ≫ φ).app _ k₀) hGU).trans ?_
    rw [hx₀]
    exact const_app_zero x₀ k₀
  obtain ⟨h, hh₀, hh₁, hhU, -⟩ := exists_cylinder_with_end hU hall ⊥ (Subcomplex.ofSimplex k₀)
    bot_le c (const ⟨k₀, Subcomplex.mem_ofSimplex_obj k₀⟩)
    (hc₀.trans (by ext d y; rfl)) hc₁
    (fun d l t hl => by
      have h' := congrArg (fun φ : (Subcomplex.ofSimplex k₀ : SSet.{u}) ⊗ Δ[1] ⟶ K =>
        φ.app d (⟨l, hl⟩, t)) hck
      exact Set.mem_of_eq_of_mem h' hl)
    G (const x) (by rw [const_comp, hx, hGU, hc.choose])
    (by rw [hι, const_comp, comp_const])
  have hU' : h ≫ U = h₀ := hhU.trans hGU
  exact ⟨h, x, hh₀.trans hG₀, hU', hx,
    isColimitCocone_of_comp_leftFibration hU hall hk₀ hh₁ (hU'.symm ▸ hx.symm ▸ hc)⟩

/-- A left fibration lifts colimits of a shape with a strongly initial vertex. -/
theorem hasColimitsOfShape_of_leftFibration (H : HasColimitsOfShape K A₀) :
    HasColimitsOfShape K A := fun p => by
  obtain ⟨h₀, x₀, hp, hc⟩ := H (p ≫ U)
  obtain ⟨h, x, hh, -, -, hh'⟩ := exists_isColimitCocone_lift hU hall hk₀ p hp hc
  exact ⟨h, x, hh, hh'⟩

/-- A left fibration preserves the colimits of a shape with a strongly initial vertex that exist in
its target. -/
theorem preservesColimitsOfShape_of_leftFibration [Quasicategory A] [Quasicategory A₀]
    (H : HasColimitsOfShape K A₀) : PreservesColimitsOfShape K U := by
  rintro h x ⟨hx, hs⟩
  obtain ⟨h₀, x₀, hp, hc⟩ := H ((ι₀ ≫ h) ≫ U)
  obtain ⟨h', x', hh', rfl, rfl, hc'⟩ := exists_isColimitCocone_lift hU hall hk₀ _ hp hc
  have hs' := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h' x' hh' hc'.choose).1 hc'
  obtain ⟨e, ⟨I⟩⟩ := IsStronglyInitial.exists_invStruct hs' hs
  let P := altSlice.postcomp U (Category.assoc ι₀ h U)
  have hi : IsStronglyInitial (P.app _ (altSlice.coconeVertexOf h' x' hh' hc'.choose)) := by
    have hh'' : ι₀ ≫ h' ≫ U = ι₀ ≫ h ≫ U := by rw [← Category.assoc, hh', Category.assoc]
    have := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (h' ≫ U) _ hh''
      (ι₁_comp_comp_eq_const U hc'.choose)).1 hc
    refine Eq.mpr (congrArg IsStronglyInitial ?_) this
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact Category.assoc _ _ _
    · exact const_comp x' U
  refine ⟨ι₁_comp_comp_eq_const U hx, ?_⟩
  rw [← altSlice.postcomp_app_coconeVertex U h x hx]
  exact hi.of_invStruct (I.map P)

/-- A map of left fibrations preserves the colimits of a shape with a strongly initial vertex
that the map of their bases preserves. -/
theorem preservesColimitsOfShape_of_square [Quasicategory A] [Quasicategory A₀]
    (H : HasColimitsOfShape K A₀) {B B₀ : SSet.{u}} {W : B ⟶ B₀} (hW : IsCoCartesianFibration W)
    (hWall : ∀ e, IsCoCartesianEdge W e) {F : A ⟶ B} {F₀ : A₀ ⟶ B₀} (hF : F ≫ W = U ≫ F₀)
    (hF₀ : PreservesColimitsOfShape K F₀) : PreservesColimitsOfShape K F := fun h x hc => by
  have h₁ := hF₀ _ _ (preservesColimitsOfShape_of_leftFibration hU hall hk₀ H h x hc)
  rw [Category.assoc, ← hF, ← Category.assoc] at h₁
  refine isColimitCocone_of_comp_leftFibration hW hWall hk₀ (ι₁_comp_comp_eq_const F hc.choose) ?_
  refine Eq.mp (congrArg (IsColimitCocone _) ?_) h₁
  exact (congrArg (fun φ : A ⟶ B₀ => φ.app _ x) hF).symm

end

end InfinityCat
