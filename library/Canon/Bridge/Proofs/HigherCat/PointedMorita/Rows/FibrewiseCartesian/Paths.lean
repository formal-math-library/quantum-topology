/-
Ends of invertible paths as fibrations of quasicategories.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.MonomorphismLifting
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.CoreFibration
import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathStart
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationEquivalence

/-!
# The ends of invertible paths

For a map of quasicategories the end map from its invertible paths is an inner fibration which
lifts equivalences with given starts.  A map which is a weak equivalence on the cores of the maps
out of every simplex is a categorical equivalence: every simplex is then the end of an invertible
path from an image, and relative lifts exist up to invertible homotopy.

## Main results

* `SSet.innerFibration_pathEnd`, `SSet.exists_lift_pathEnd`
* `SSet.isCategoricalEquivalence_of_isWeakEquivalence_coreMap`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open MonoidalClosed (curry uncurry)

namespace SSet

variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]

/-- The ends of invertible paths form an inner fibration. -/
theorem innerFibration_pathEnd (f : X ⟶ Y) : InnerFibration (pathEnd f) := by
  rw [innerFibration_iff]
  rintro _ _ _ @⟨n, i, h0, hn⟩
  refine ⟨fun {a b} sq => ?_⟩
  let S : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, i]
  obtain ⟨H, hH, hHw⟩ := exists_homotopy_pathSpace a
  obtain ⟨z, hz⟩ := Quasicategory.hornFilling h0 hn (a ≫ pathStart f)
  obtain ⟨g, hg₀, hg₁, hgH⟩ := InfinityCat.exists_glueEnds S (G := H.h) (g₀ := z ≫ f) (g₁ := b)
    (H.h₀.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) hz).trans (Category.assoc _ _ _))))
    (H.h₁.trans sq.w)
  obtain ⟨F, hF⟩ := InfinityCat.exists_inner_extension (innerAnodyneExtensions_unionProd_ι' S
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) (innerAnodyneExtensions.horn_ι h0 hn)) g
  have hF' : ∀ d q (hq : q ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d),
      F.app d q = g.app d ⟨q, hq⟩ := fun d q hq => congrArg (fun φ => φ.app d ⟨q, hq⟩) hF
  have hend : ∀ (d : SimplexCategoryᵒᵖ) (q : (Δ[n + 2] : SSet.{u}).obj d) (j : Fin 2),
      (q, InfinityCat.endSimplex d j) ∈
        (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := fun d q j =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  let K : Homotopy (z ≫ f) b := Homotopy.ofCylinder F
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun q =>
      (hF' d _ (hend d q 0)).trans (hg₀ d _ rfl))
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun q =>
      (hF' d _ (hend d q 1)).trans (hg₁ d _ rfl))
  have hKH : S.ι ▷ Δ[1] ≫ K.h = H.h :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨q, t⟩ =>
      (hF' d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr q.2))).trans (hgH d _ q.2)
  have hK : K.IsInvertible := fun x => by
    let x' : (S : SSet.{u}) _⦋0⦌ := ⟨x, by
      change x ∈ (SSet.horn (n + 2) i).obj _
      rw [horn_obj_zero]; trivial⟩
    refine isEquivalenceEdge_of_edge_eq ?_ (hH x')
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hKH (op ⦋1⦌))
      (((Edge.id x').edge, stdSimplex.objMk₁ 1) : ((S : SSet.{u}) ⊗ Δ[1]) _⦋1⦌)).symm
  obtain ⟨l, hl, hlb, hlp⟩ := exists_hom_pathSpace z K hK
  refine ⟨⟨⟨l, ?_, hlb⟩⟩⟩
  refine hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => PathSimplex.ext ?_ ?_
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((congrArg (S.ι ≫ ·) hl).trans hz.symm) d) w
  · show (l.app d (S.ι.app d w)).path = (a.app d w).path
    rw [hlp, ← yonedaEquiv_symm_comp, comp_whiskerRight_assoc, hKH]
    exact hHw d w

/-- Equivalences lift along the ends of invertible paths with given starts. -/
theorem exists_lift_pathEnd (f : X ⟶ Y) (x : (pathSpace_o f) _⦋0⦌) (e : Y _⦋1⦌)
    (h : Y.δ 1 e = (pathEnd f).app _ x) (he : IsEquivalenceEdge_o (Edge.mk' e)) :
    ∃ s : (pathSpace_o f) _⦋1⦌, (pathSpace_o f).δ 1 s = x ∧ (pathEnd f).app _ s = e ∧
      IsEquivalenceEdge_o (Edge.mk' s) := by
  obtain ⟨H, hH, hHw⟩ := exists_homotopy_pathSpace (yonedaEquiv.symm x)
  let t : Δ[1] ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  -- the path of `x` followed by `e`
  let p₀ : Δ[1] ⟶ Y := lift t (𝟙 _) ≫ H.h
  have hend : ∀ j : Fin 2, stdSimplex.δ j.rev ≫ p₀ =
      lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H.h := fun j => by
    rw [← Category.assoc]
    refine congrArg (· ≫ H.h) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    fin_cases j
    · simp [stdSimplex.δ_one_eq_const]
    · simp [stdSimplex.δ_zero_eq_const]
  have w : stdSimplex.δ (0 : Fin 2) ≫ p₀ = stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm e := by
    refine (hend 1).trans (H.h₁.trans ?_)
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, h, yonedaEquiv_symm_comp]
  obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling (S := Y) (n := 2) (i := 1) (by decide) (by decide)
    (horn₂₁.isPushout.desc _ _ w)
  have hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = p₀ := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by simp), Category.assoc, ← hτ]
    exact horn₂₁.isPushout.inl_desc _ _ _
  have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = yonedaEquiv.symm e := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by simp), Category.assoc, ← hτ]
    exact horn₂₁.isPushout.inr_desc _ _ _
  -- the square with a constant bottom
  let m : Fin 2 × Fin 2 →o Fin 3 :=
    ⟨fun q => if q.2 = 0 then 0 else if q.1 = 0 then 1 else 2, by decide⟩
  let L : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y := InfinityCat.mapOfPair m ≫ τ
  have hL : ∀ (j : Fin 3) (u : Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]),
      u ≫ InfinityCat.mapOfPair m = stdSimplex.δ j → u ≫ L = stdSimplex.δ j ≫ τ := fun j u hu => by
    rw [← Category.assoc, hu]
  let start : Δ[1] ⟶ X := t ≫ yonedaEquiv.symm x ≫ pathStart f
  have hL₀ : ι₀ ≫ L = start ≫ f := by
    have h₁ : (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ InfinityCat.mapOfPair m =
        t ≫ stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_
      exact stdSimplex.ext _ _ fun k => rfl
    show ι₀ ≫ InfinityCat.mapOfPair m ≫ τ = _
    rw [reassoc_of% h₁, hτ₂]
    exact ((congrArg (t ≫ ·) ((hend 0).trans H.h₀)).trans (by simp [start]))
  have hL₁ : ι₁ ≫ L = yonedaEquiv.symm e := by
    refine (hL 0 _ ?_).trans hτ₀
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_
    refine stdSimplex.ext _ _ fun k => ?_
    show (m (stdSimplex.asOrderHom q k, 1) : Fin 3) = Fin.succAbove 0 (stdSimplex.asOrderHom q k)
    generalize stdSimplex.asOrderHom q k = c
    fin_cases c <;> rfl
  let K : Homotopy (start ≫ f) (yonedaEquiv.symm e) := Homotopy.ofCylinder L hL₀ hL₁
  have hp₀ : IsEquivalenceEdge_o (Edge.mk' (yonedaEquiv p₀)) :=
    isEquivalenceEdge_of_edge_eq (e := H.track (stdSimplex.obj₀Equiv.symm 0))
      (congrArg (H.h.app _) (Prod.ext
        (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
        (stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl))) (hH _)
  have hK : K.IsInvertible := fun c => by
    let c₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := c
    have hc : ∀ (j : Fin 3), (∀ k : Fin 2, m (stdSimplex.asOrderHom c₁ 0, k) =
        Fin.succAbove j k) → (K.track c).edge = yonedaEquiv (stdSimplex.δ j ≫ τ) := fun j hj => by
      refine (congrArg (τ.app _) (stdSimplex.ext _ _ fun k => ?_)).trans rfl
      fin_cases k
      · exact hj 0
      · exact hj 1
    obtain ⟨d, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective c
    fin_cases d
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ hp₀
      exact ((hc 2 fun k => by fin_cases k <;> rfl).trans (congrArg yonedaEquiv hτ₂)).symm
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
        ((Canon.isEquivalenceEdge_triangle (yonedaEquiv τ) ?_).1 ?_)
      · exact (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (hc 1 fun k => by
          fin_cases k <;> rfl).symm
      · rwa [← stdSimplex.yonedaEquiv_δ_comp, hτ₀, Equiv.apply_symm_apply]
      · rwa [← stdSimplex.yonedaEquiv_δ_comp, hτ₂]
  obtain ⟨l, hl, hlb, hlp⟩ := exists_hom_pathSpace start K hK
  have hls : stdSimplex.δ (1 : Fin 2) ≫ l = yonedaEquiv.symm x := by
    refine hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => PathSimplex.ext ?_ ?_
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hl) d) w).trans ?_
      exact congrArg ((yonedaEquiv.symm x ≫ pathStart f).app d)
        (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
    · show (l.app d ((stdSimplex.δ (1 : Fin 2)).app d w)).path = ((yonedaEquiv.symm x).app d w).path
      rw [hlp, ← hHw, ← yonedaEquiv_symm_comp, comp_whiskerRight_assoc]
      refine congrArg (yonedaEquiv.symm w ▷ Δ[1] ≫ ·) ?_
      have h₂ : stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{u}) ≫ InfinityCat.mapOfPair m =
          snd _ _ ≫ stdSimplex.δ (2 : Fin 3) := by
        refine SSet.hom_ext fun d' => ConcreteCategory.hom_ext _ _ fun q => ?_
        refine stdSimplex.ext _ _ fun k => ?_
        show (m (Fin.succAbove 1 (stdSimplex.asOrderHom q.1 k), stdSimplex.asOrderHom q.2 k) :
          Fin 3) = Fin.succAbove 2 (stdSimplex.asOrderHom q.2 k)
        rw [Subsingleton.elim (α := Fin 1) (stdSimplex.asOrderHom q.1 k) 0]
        generalize stdSimplex.asOrderHom q.2 k = c
        fin_cases c <;> rfl
      show stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{u}) ≫ InfinityCat.mapOfPair m ≫ τ = H.h
      rw [reassoc_of% h₂, hτ₂, ← Category.assoc]
      refine (congrArg (· ≫ H.h) ?_).trans (Category.id_comp _)
      exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  refine ⟨yonedaEquiv l, ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hls, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, hlb, Equiv.apply_symm_apply]
  · have hs := rlp_pathStart f
    have := quasicategory_of_rlp hs
    refine ((isCategoricalEquivalence_of_rlp hs).isEquivalenceEdge_app_iff _).1 ?_
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      (isEquivalenceEdge_σ ((pathStart f).app _ x))
    rw [← yonedaEquiv_comp, hl, yonedaEquiv_comp]
    have e : yonedaEquiv t = (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    rw [e, σ_naturality_apply, NatTrans.comp_app_apply]
    refine congrArg (fun y => X.σ 0 ((pathStart f).app _ y))
      ((yonedaEquiv.apply_symm_apply x).symm.trans
        (congrArg ((yonedaEquiv.symm x).app (op ⦋0⦌)) ?_))
    exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A map which is a weak equivalence on the cores of the maps out of every simplex is a
categorical equivalence. -/
theorem isCategoricalEquivalence_of_isWeakEquivalence_coreMap (G : X ⟶ Y)
    (h : ∀ q : ℕ, HigherCat.IsWeakEquivalence (coreMap ((ihom Δ[q]).map G))) :
    IsCategoricalEquivalence_o G := by
  have := fun K : SSet.{u} => SSet.kanComplex_core_of_quasicategory ((ihom K).obj X)
  have := fun K : SSet.{u} => SSet.kanComplex_core_of_quasicategory ((ihom K).obj Y)
  have hr := HigherCat.Bridge.rlp_toRange_pathEnd G fun q =>
    HigherCat.Bridge.isHomotopyPullback_diag_of_isWeakEquivalence (h q)
  have htop : Subcomplex.range (pathEnd G) = ⊤ := by
    refine top_unique fun m y _ => ?_
    obtain ⟨n⟩ := m
    induction n using SimplexCategory.rec with | _ n => ?_
    let y' : Δ[0] ⟶ (core ((ihom (Δ[n] : SSet.{u})).obj Y) : SSet.{u}) :=
      Subcomplex.lift _ (HigherCat.Bridge.range_le_core_of_point (yonedaEquiv.symm y))
    obtain ⟨c, hc⟩ := (h n).bijective_mapπ₀.2 (SSet.π₀.mk (yonedaEquiv y'))
    induction c using SSet.π₀.rec with | _ s =>
    rw [SSet.mapπ₀_mk] at hc
    obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ hc
    let z₀ : Δ[0] ⟶ (core ((ihom (Δ[n] : SSet.{u})).obj X) : SSet.{u}) := yonedaEquiv.symm s
    let ε : Δ[1] ⟶ (core ((ihom (Δ[n] : SSet.{u})).obj Y) : SSet.{u}) := yonedaEquiv.symm e.edge
    have hε₀ : stdSimplex.δ (1 : Fin 2) ≫ ε = z₀ ≫ coreMap ((ihom Δ[n]).map G) := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, yonedaEquiv_symm_comp]
    have hε₁ : stdSimplex.δ (0 : Fin 2) ≫ ε = y' := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, Equiv.symm_apply_apply]
    let u : (Δ[n] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    let z : (Δ[n] : SSet.{u}) ⟶ X := lift (𝟙 _) u ≫ uncurry (z₀ ≫ (core _).ι)
    let W : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Y := uncurry (ε ≫ (core _).ι)
    have hW : ∀ j : Fin 2, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ W =
        lift (𝟙 _) u ≫ uncurry ((stdSimplex.δ j.rev ≫ ε) ≫ (core _).ι) := fun j => by
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left, ← Category.assoc]
      congr 1
      fin_cases j <;> ext : 1 <;> simp [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
        SSet.comp_const]
    let K : Homotopy (z ≫ G) (yonedaEquiv.symm y) := Homotopy.ofCylinder W
      (by
        refine (hW 0).trans ?_
        show _ ≫ uncurry ((stdSimplex.δ (1 : Fin 2) ≫ ε) ≫ _) = _
        rw [hε₀, Category.assoc, show coreMap ((ihom Δ[n]).map G) ≫ (core _).ι =
          (core _).ι ≫ (ihom Δ[n]).map G from rfl, ← Category.assoc z₀,
          MonoidalClosed.uncurry_natural_right, Category.assoc])
      (by
        refine (hW 1).trans ?_
        show _ ≫ uncurry ((stdSimplex.δ (0 : Fin 2) ≫ ε) ≫ _) = _
        rw [hε₁, Subcomplex.lift_ι, MonoidalClosed.uncurry_curry, ← Category.assoc,
          CartesianMonoidalCategory.lift_fst, Category.id_comp])
    have hK : K.IsInvertible := fun c => by
      refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
        (isEquivalenceEdge_uncurry_core ε c (stdSimplex.objMk₁ 1))
      exact congrArg (fun w => W.app _ (w, stdSimplex.objMk₁ (n := 1) 1)) (Edge.id_edge c).symm
    obtain ⟨l, -, hlb, -⟩ := exists_hom_pathSpace z K hK
    refine ⟨yonedaEquiv l, ?_⟩
    rw [← yonedaEquiv_comp, hlb]
    exact yonedaEquiv.apply_symm_apply y
  have hs := rlp_pathStart G
  have : Quasicategory (pathSpace_o G) := quasicategory_of_rlp hs
  have : IsIso (Subcomplex.range (pathEnd G)).ι := by rw [htop]; infer_instance
  have he : (MorphismProperty.monomorphisms SSet.{u}).rlp (pathEnd G) := by
    rw [show pathEnd G = Subfunctor.toRange (pathEnd G) ≫ (Subcomplex.range (pathEnd G)).ι from
      (Subfunctor.toRange_ι _).symm]
    exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 hr
  have hc : IsCategoricalEquivalence_o (constPath G) := by
    refine IsCategoricalEquivalence_o.of_comp (isCategoricalEquivalence_of_rlp hs) ?_
    rw [show constPath G ≫ pathStart G = 𝟙 X from
      NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => rfl)]
    exact isCategoricalEquivalence_of_isIso _
  exact constPath_pathEnd G ▸ hc.comp (isCategoricalEquivalence_of_rlp he)

end SSet
