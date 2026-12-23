/-
Maps from nerves of groups into spaces without higher homotopy groups.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.FusionFieldTheory.Proofs.Boundary.PathTriangle
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Square
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Canon.Lemmas.Quasicategory.NerveMaps
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Maps from the nerve of a group into an aspherical space

Loops of a Kan complex have one arrow in its constant simplicial space exactly when they have one
class in the path groupoid, and the arrows compose as the classes do. Hence loops that compose as
the elements of a group are, up to inversion and homotopy, the values of a map from the nerve of
the group, as soon as the boundaries of the simplices of dimension at least three bound: the pairs
of a simplex of the space and one of the nerve with the prescribed classes of edges map to the
nerve by a map with the right lifting property against the boundary inclusions, hence against all
monomorphisms, so this map has a section.

## Main results

* `HigherCat.pathArrow_eq_iff_cls_eq`, `HigherCat.isComposite_pathArrow_iff_cls`: arrows of loops
  and their classes.
* `HigherCat.exists_map_nerve`: **the map from the nerve.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace HigherCat

open Canon.PathGroupoid (cls homotopyEdge_natural)

variable {K : SSet.{0}}

/-- The restriction of a family of paths to a point of the parameters is the path there. -/
theorem lift_id_const_uncurry {φ : (Δ[1] : SSet.{0}) ⟶ pathSpace K} {t : Fin 2}
    {R : Δ[1] ⟶ K} (h : intervalVertex t ≫ φ = pathSpace.ofHom R) :
    lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm t)) ≫
      MonoidalClosed.uncurry φ = R := by
  have e : lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm t)) =
      lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
        (Δ[1] : SSet.{0}) ◁ intervalVertex t := by
    rw [lift_whiskerLeft, SSet.comp_const]
  rw [e, Category.assoc, ← MonoidalClosed.uncurry_natural_left, h, pathSpace.ofHom,
    MonoidalClosed.uncurry_curry, lift_fst_assoc, Category.id_comp]

variable [SSet.KanComplex K]

/-- A square of loops commutes in the path groupoid. -/
theorem cls_comp_eq_of_square {s : K _⦋0⦌} (H : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ K)
    (a b c d : SSet.Edge s s)
    (ha : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H =
      SSet.yonedaEquiv.symm a.edge)
    (hb : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H =
      SSet.yonedaEquiv.symm b.edge)
    (hc : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H =
      SSet.yonedaEquiv.symm c.edge)
    (hd : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H =
      SSet.yonedaEquiv.symm d.edge) :
    cls a ≫ cls d = cls c ≫ cls b := by
  let v : Fin 2 → (Δ[1] : SSet.{0}) _⦋0⦌ := fun i => SSet.stdSimplex.obj₀Equiv.symm i
  let e : SSet.Edge (v 0) (v 1) := SSet.Edge.mk (SSet.yonedaEquiv (𝟙 _))
    (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
  have hι : ∀ (f : (Δ[1] : SSet.{0}) ⟶ K) (w : K _⦋1⦌), f = SSet.yonedaEquiv.symm w →
      f.app (op ⦋1⦌) e.edge = w := fun f w h => by
    subst h
    exact Equiv.apply_symm_apply SSet.yonedaEquiv w
  have h₀ : (e.map (SSet.ι₀ ≫ H)).edge = a.edge := hι _ _ ha
  have h₁ : (e.map (SSet.ι₁ ≫ H)).edge = b.edge := hι _ _ hb
  have hv : ∀ (i : Fin 2) (w : K _⦋1⦌),
      lift (SSet.const (v i)) (𝟙 _) ≫ H = SSet.yonedaEquiv.symm w →
      (Canon.PathGroupoid.homotopyEdge H (v i)).edge = w := fun i w h => by
    rw [Canon.PathGroupoid.homotopyEdge_edge, ← Equiv.apply_symm_apply SSet.yonedaEquiv w, ← h,
      SSet.yonedaEquiv_comp]
    refine congrArg (H.app _) (Prod.ext ?_ ?_)
    · ext k; fin_cases k <;> rfl
    · ext k; fin_cases k <;> rfl
  have hend : ∀ {x y : K _⦋0⦌} (u : SSet.Edge x y) (w : SSet.Edge s s), u.edge = w.edge →
      x = s ∧ y = s := fun u w h =>
    ⟨by rw [← u.src_eq, h, w.src_eq], by rw [← u.tgt_eq, h, w.tgt_eq]⟩
  have gen : ∀ {x y z w : K _⦋0⦌} (e₀ : SSet.Edge x z) (f₁ : SSet.Edge z w) (f₀ : SSet.Edge x y)
      (e₁ : SSet.Edge y w), e₀.edge = a.edge → f₁.edge = d.edge → f₀.edge = c.edge →
      e₁.edge = b.edge → cls e₀ ≫ cls f₁ = cls f₀ ≫ cls e₁ → cls a ≫ cls d = cls c ≫ cls b := by
    intro x y z w e₀ f₁ f₀ e₁ k₀ k₁ k₂ k₃ hn
    obtain ⟨rfl, rfl⟩ := hend e₀ a k₀
    obtain ⟨-, rfl⟩ := hend f₁ d k₁
    obtain ⟨-, rfl⟩ := hend f₀ c k₂
    rwa [SSet.Edge.ext k₀, SSet.Edge.ext k₁, SSet.Edge.ext k₂, SSet.Edge.ext k₃] at hn
  exact gen _ _ _ _ h₀ (hv 1 _ hd) (hv 0 _ hc) h₁ (homotopyEdge_natural H e)

/-- **Loops with one arrow have one class.** -/
theorem cls_eq_of_pathArrow_eq {s : K _⦋0⦌} (P Q : SSet.Edge s s)
    (h : pathArrow (SSet.yonedaEquiv.symm P.edge) = pathArrow (SSet.yonedaEquiv.symm Q.edge)) :
    cls P = cls Q := by
  let Y := constSimplicialSpace K
  have hc : ∀ i, intervalVertex i ≫ (SSet.const s : Δ[1] ⟶ K) = SSet.const s :=
    fun i => SSet.comp_const _ _
  have key : ∀ (R : Δ[1] ⟶ K) (h₀ : intervalVertex 0 ≫ R = SSet.const s)
      (h₁ : intervalVertex 1 ≫ R = SSet.const s),
      pathArrow R = (⟨s, s, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint Y s
        (SSet.const s) R (hc 0) (hc 1) h₀ h₁))⟩ : HoArrow Y) := by
    intro R h₀ h₁
    have gen : ∀ (x y : K _⦋0⦌) (_ : x = s) (_ : y = s)
        (p₀ : intervalVertex 0 ≫ (SSet.const x : Δ[1] ⟶ K) = SSet.const x)
        (p₁ : intervalVertex 1 ≫ (SSet.const x : Δ[1] ⟶ K) = SSet.const x)
        (q₀ : intervalVertex 0 ≫ R = SSet.const x) (q₁ : intervalVertex 1 ≫ R = SSet.const y),
        (⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint Y x (SSet.const x) R
            p₀ p₁ q₀ q₁))⟩ : HoArrow Y) =
          ⟨s, s, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint Y s
            (SSet.const s) R (hc 0) (hc 1) h₀ h₁))⟩ := by
      rintro x y rfl rfl p₀ p₁ q₀ q₁
      rfl
    exact gen _ _ ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _))
      ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _)) _ _ _ _
  let P' := SSet.yonedaEquiv.symm P.edge
  let Q' := SSet.yonedaEquiv.symm Q.edge
  have hP₀ := intervalVertex_zero_comp_edge P
  have hP₁ := intervalVertex_one_comp_edge P
  have hQ₀ := intervalVertex_zero_comp_edge Q
  have hQ₁ := intervalVertex_one_comp_edge Q
  rw [key _ hP₀ hP₁, key _ hQ₀ hQ₁] at h
  have hY : ∀ n : ℕ, SSet.KanComplex (Y _⦋n⦌) := fun _ => ‹SSet.KanComplex K›
  have := CobordismLow.DimensionTwo.DualPart.kanComplex_mapSpace hY s s
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq (K := mapSpace Y s s)
    (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
  let E' : Δ[1] ⟶ mapSpace Y s s := SSet.yonedaEquiv.symm E.edge
  have hE₀ := (intervalVertex_zero_comp_edge E).trans (eq_const_yonedaEquiv _).symm
  have hE₁ := (intervalVertex_one_comp_edge E).trans (eq_const_yonedaEquiv _).symm
  let Φ : Δ[1] ⟶ pathSpace (K ⊗ K) := E' ≫ hoPullback.path _ _
  have hΦ₀ : intervalVertex 0 ≫ Φ = pathSpace.ofHom (lift (SSet.const s) P') := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hoPullback.path _ _) hE₀).trans
      (hoPullback.mk_path _ _ _ _ _))
  have hΦ₁ : intervalVertex 1 ≫ Φ = pathSpace.ofHom (lift (SSet.const s) Q') := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hoPullback.path _ _) hE₁).trans
      (hoPullback.mk_path _ _ _ _ _))
  let α : Δ[1] ⟶ K := E' ≫ hoPullback.fst _ _
  have hs : Φ ≫ pathSpace.ev (K ⊗ K) 0 = lift α α :=
    (Category.assoc _ _ _).trans ((congrArg (E' ≫ ·) (hoPullback.condition₀ _ _)).symm.trans
      ((Category.assoc _ _ _).symm.trans (by
        change α ≫ lift (𝟙 K) (𝟙 K) = _
        rw [comp_lift, Category.comp_id])))
  have ht : Φ ≫ pathSpace.ev (K ⊗ K) 1 = lift (SSet.const s) (SSet.const s) :=
    (Category.assoc _ _ _).trans ((congrArg (E' ≫ ·) (hoPullback.condition₁ _ _)).symm.trans
      ((Category.assoc _ _ _).symm.trans (by
        rw [comp_lift, SSet.comp_const])))
  have hα : ∀ i, intervalVertex i ≫ α = SSet.const s := fun i => by
    fin_cases i
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hoPullback.fst _ _) hE₀).trans
        (hoPullback.mk_fst _ _ _ _ _))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hoPullback.fst _ _) hE₁).trans
        (hoPullback.mk_fst _ _ _ _ _))
  let A : SSet.Edge s s := (edgeOfEndpoints α (hα 0) (hα 1)).ofEq
    (SSet.yonedaEquiv_const _) (SSet.yonedaEquiv_const _)
  have hid : (SSet.const s : Δ[1] ⟶ K) = SSet.yonedaEquiv.symm (SSet.Edge.id s).edge :=
    (Equiv.symm_apply_apply _ _).symm.trans (congrArg SSet.yonedaEquiv.symm (by
      exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => K.map k.op s) (Subsingleton.elim _ _)))
  have hA : α = SSet.yonedaEquiv.symm A.edge := (Equiv.symm_apply_apply _ _).symm
  let Φ₁ : Δ[1] ⟶ pathSpace K := Φ ≫ (ihom Δ[1]).map (fst K K)
  let Φ₂ : Δ[1] ⟶ pathSpace K := Φ ≫ (ihom Δ[1]).map (snd K K)
  have hΦ : ∀ {t : Fin 2} {R : Δ[1] ⟶ K ⊗ K}, intervalVertex t ≫ Φ = pathSpace.ofHom R →
      ∀ π : K ⊗ K ⟶ K,
      lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm t)) ≫
        MonoidalClosed.uncurry (Φ ≫ (ihom Δ[1]).map π) = R ≫ π := fun hR π =>
    lift_id_const_uncurry (by rw [← Category.assoc, hR, pathSpace.ofHom_map])
  have hev : ∀ (i : Fin 2) (π : K ⊗ K ⟶ K),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{0})) ≫
        MonoidalClosed.uncurry (Φ ≫ (ihom Δ[1]).map π) = (Φ ≫ pathSpace.ev (K ⊗ K) i) ≫ π :=
    fun i π => (pathSpace.comp_ev (Φ ≫ (ihom Δ[1]).map π) i).symm.trans (by
      rw [Category.assoc, pathSpace.map_ev, Category.assoc])
  have e₁ := cls_comp_eq_of_square (MonoidalClosed.uncurry Φ₁)
    (SSet.Edge.id s) (SSet.Edge.id s) A (SSet.Edge.id s)
    (by rw [hΦ hΦ₀, lift_fst, hid]) (by rw [hΦ hΦ₁, lift_fst, hid])
    (by rw [hev, hs, lift_fst, hA]) (by rw [hev, ht, lift_fst, hid])
  have e₂ := cls_comp_eq_of_square (MonoidalClosed.uncurry Φ₂)
    P Q A (SSet.Edge.id s)
    (by rw [hΦ hΦ₀, lift_snd]) (by rw [hΦ hΦ₁, lift_snd])
    (by rw [hev, hs, lift_snd, hA]) (by rw [hev, ht, lift_snd, hid])
  simp only [Canon.PathGroupoid.cls_id, Category.comp_id] at e₁ e₂
  rw [e₂, ← e₁, Category.id_comp]

/-- **Paths along loops compose as their classes.** -/
theorem isComposite_pathArrow_iff_cls {s : K _⦋0⦌} (a b c : SSet.Edge s s) :
    HoArrow.IsComposite (pathArrow (SSet.yonedaEquiv.symm a.edge))
        (pathArrow (SSet.yonedaEquiv.symm b.edge)) (pathArrow (SSet.yonedaEquiv.symm c.edge)) ↔
      cls a ≫ cls b = cls c := by
  have hK : IsSegalSpace (constSimplicialSpace K) := isSegalSpace_const _
  let p : HoPoint hK := ⟨s⟩
  have hend : ∀ (e : SSet.Edge s s) i, pathEnd (SSet.yonedaEquiv.symm e.edge) i = p.point :=
    fun e i => by
      refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv_const s)
      fin_cases i
      exacts [intervalVertex_zero_comp_edge e, intervalVertex_one_comp_edge e]
  choose f hf using fun e : SSet.Edge s s => HoPoint.exists_arrow_eq (hZ := hK)
    (pathArrow (SSet.yonedaEquiv.symm e.edge)) (p := p) (q := p) (hend e 0) (hend e 1)
  have key : ∀ a b c : SSet.Edge s s, cls a ≫ cls b = cls c → f a ≫ f b = f c := by
    intro a b c h
    obtain ⟨t⟩ := Canon.PathGroupoid.nonempty_compStruct h
    have side : ∀ (e : SSet.Edge s s) (k : Fin 3), K.δ k t.simplex = e.edge →
        HoPoint.arrow (f e) =
          (pathArrow (SSet.stdSimplex.δ k ≫ SSet.yonedaEquiv.symm t.simplex)).map
            (constMap (constSimplicialSpace K)) := fun e k hk => by
      rw [show constMap (constSimplicialSpace K) = 𝟙 _ from NatTrans.ext (funext fun _ ↦ rfl),
        HoPoint.map_id_arrow_eq,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hk]
      exact hf e
    exact HoPoint.comp_eq_of_pathTriangle (Z := constSimplicialSpace K) (hZ := hK)
      (SSet.yonedaEquiv.symm t.simplex) (f a) (f b) (f c)
      (side a 2 t.d₂) (side b 0 t.d₀) (side c 1 t.d₁)
  constructor
  · intro h
    obtain ⟨c', hc'⟩ := Canon.PathGroupoid.cls_surjective (cls a ≫ cls b)
    rw [← hf a, ← hf b, ← hf c, HoPoint.isComposite_arrow_iff, key a b c' hc'.symm] at h
    rw [← hc']
    exact cls_eq_of_pathArrow_eq c' c (((hf c').symm.trans (congrArg _ h)).trans (hf c))
  · intro h
    rw [← hf a, ← hf b, ← hf c, HoPoint.isComposite_arrow_iff]
    exact key a b c h

/-- **Loops have one arrow exactly when they have one class.** -/
theorem pathArrow_eq_iff_cls_eq {s : K _⦋0⦌} (a b : SSet.Edge s s) :
    pathArrow (SSet.yonedaEquiv.symm a.edge) = pathArrow (SSet.yonedaEquiv.symm b.edge) ↔
      cls a = cls b := by
  refine ⟨cls_eq_of_pathArrow_eq a b, fun h => ?_⟩
  have ha := (isComposite_pathArrow_iff_cls a (SSet.Edge.id s) a).2 (by simp)
  have hb := (isComposite_pathArrow_iff_cls a (SSet.Edge.id s) b).2 (by simp [h])
  exact HoArrow.IsComposite.unique (isSegalSpace_const _) ha hb

open SSet.NerveMaps (arrow pair) in
/-- **The nerve of a group maps into an aspherical space.** Loops of a Kan complex composing as the
elements of a group, in a space whose boundaries of simplices of dimension at least three bound,
are the values of a map from the nerve of the group, up to inversion and homotopy. -/
theorem exists_map_nerve {Γ : Type} [Group Γ] (s : K _⦋0⦌)
    (l : Γ → (Δ[1] ⟶ K)) (hl : ∀ γ i, intervalVertex i ≫ l γ = SSet.const s)
    (hmul : ∀ γ δ, HoArrow.IsComposite (pathArrow (l γ)) (pathArrow (l δ))
      (pathArrow (l (γ * δ))))
    (hK : ∀ m, 3 ≤ m → ∀ f : (∂Δ[m] : SSet.{0}) ⟶ K, ∃ g : Δ[m] ⟶ K, ∂Δ[m].ι ≫ g = f) :
    ∃ f : nerve (SingleObj Γ) ⟶ K,
      f.app (op ⦋0⦌) ((Functor.const (Fin 1)).obj (SingleObj.star Γ)) = s ∧
      ∀ γ : Γ, pathArrow (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) (ComposableArrows.mk₁
          (show SingleObj.star Γ ⟶ SingleObj.star Γ from γ)))) = pathArrow (l γ⁻¹) := by
  let L : Γ → SSet.Edge s s := fun γ => (edgeOfEndpoints (l γ) (hl γ 0) (hl γ 1)).ofEq
    (SSet.yonedaEquiv_const s) (SSet.yonedaEquiv_const s)
  have hL : ∀ γ, l γ = SSet.yonedaEquiv.symm (L γ).edge := fun γ =>
    (Equiv.symm_apply_apply _ _).symm
  have hc : ∀ γ δ, cls (L γ) ≫ cls (L δ) = cls (L (γ * δ)) := fun γ δ =>
    (isComposite_pathArrow_iff_cls _ _ _).1 (by rw [← hL, ← hL, ← hL]; exact hmul γ δ)
  have hone : pathArrow (SSet.yonedaEquiv.symm (SSet.Edge.id s).edge) = pathArrow (l 1) := by
    rw [hL, pathArrow_eq_iff_cls_eq, Canon.PathGroupoid.cls_id, ← cancel_epi (cls (L 1)),
      Category.comp_id, hc, mul_one]
  let W : SSet.{0} := K ⊗ nerve (SingleObj Γ)
  let E : W.Subcomplex :=
    { obj := fun U => {z | (∀ a : Fin (U.unop.len + 1), SSet.NerveMaps.vertex (A := K) z.1 a = s) ∧
        ∀ (a b : Fin (U.unop.len + 1)) (h : a ≤ b),
          pathArrow (SSet.yonedaEquiv.symm (K.map (pair a b h).op z.1)) =
            pathArrow (l (arrow (X := U) z.2 h)⁻¹)}
      map := fun {U V} θ z hz => by
        refine ⟨fun a => (SSet.NerveMaps.vertex_map θ z.1 a).trans (hz.1 _), fun a b h => ?_⟩
        refine Eq.trans ?_ (hz.2 _ _ (θ.unop.toOrderHom.monotone h))
        refine congrArg (fun w => pathArrow (SSet.yonedaEquiv.symm w)) ?_
        change K.map _ (K.map θ z.1) = _
        rw [← Functor.map_comp_apply]
        refine congrArg (fun k : ⦋1⦌ ⟶ U.unop => K.map k.op z.1) ?_
        ext i
        fin_cases i <;> rfl }
  let p : (E : SSet.{0}) ⟶ nerve (SingleObj Γ) := E.ι ≫ snd K (nerve (SingleObj Γ))
  have hvertex : ∀ z : (E : SSet.{0}) _⦋0⦌, z.1.1 = s := fun z => by
    refine Eq.trans ?_ (z.2.1 0)
    change z.1.1 = K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z.1.1
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]
  have hedge : ∀ z : (E : SSet.{0}) _⦋1⦌, ∃ e : SSet.Edge s s, e.edge = z.1.1 ∧
      cls e = cls (L (arrow (X := op ⦋1⦌) z.1.2 (Fin.zero_le (1 : Fin 2)))⁻¹) := fun z => by
    have hf : ∀ k, K.δ k z.1.1 = s := fun k =>
      hvertex ((E : SSet.{0}).δ k z)
    refine ⟨SSet.Edge.mk z.1.1 (hf 1) (hf 0), rfl, (pathArrow_eq_iff_cls_eq _ _).1 ?_⟩
    rw [← hL]
    refine Eq.trans (congrArg (fun w => pathArrow (SSet.yonedaEquiv.symm w)) ?_)
      (z.2.2 (0 : Fin 2) 1 (Fin.zero_le _))
    change z.1.1 = K.map (pair (Y := ⦋1⦌) 0 1 _).op z.1.1
    rw [show pair (Y := ⦋1⦌) (0 : Fin 2) 1 (Fin.zero_le _) = 𝟙 _ from by
      ext i; fin_cases i <;> rfl, op_id, Functor.map_id_apply]
  have hp : (MorphismProperty.monomorphisms SSet.{0}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    rintro A B i ⟨m⟩
    refine ⟨fun {t y} sq => ?_⟩
    let x : (nerve (SingleObj Γ)) _⦋m⦌ := SSet.yonedaEquiv y
    suffices hτ : ∃ τ : Δ[m] ⟶ K, ∂Δ[m].ι ≫ τ = t ≫ E.ι ≫ fst K (nerve (SingleObj Γ)) ∧
        ((SSet.yonedaEquiv τ, x) : W _⦋m⦌) ∈ E.obj (op ⦋m⦌) by
      obtain ⟨τ, hτ, hz⟩ := hτ
      let g : Δ[m] ⟶ (E : SSet.{0}) := SSet.yonedaEquiv.symm ⟨(SSet.yonedaEquiv τ, x), hz⟩
      have hg : g ≫ E.ι = lift τ y := SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp]
        exact congrArg (E.ι.app _) (Equiv.apply_symm_apply _ _))
      refine ⟨⟨⟨g, (cancel_mono E.ι).1 ?_, ?_⟩⟩⟩
      · rw [Category.assoc, hg]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, Category.assoc]
          exact hτ
        · rw [Category.assoc, lift_snd, Category.assoc]
          exact sq.w.symm
      · rw [reassoc_of% hg, lift_snd]
    -- the simplices of the boundary
    have hbd : ∀ (τ : Δ[m] ⟶ K), ∂Δ[m].ι ≫ τ = t ≫ E.ι ≫ fst K (nerve (SingleObj Γ)) →
        ∀ {U : SimplexCategory} (θ : U ⟶ ⦋m⦌), ¬ Function.Surjective θ.toOrderHom →
          ((K.map θ.op (SSet.yonedaEquiv τ), (nerve (SingleObj Γ)).map θ.op x) : W.obj (op U)) ∈
            E.obj (op U) := by
      intro τ hτ U θ hθ
      let b : (∂Δ[m] : SSet.{0}).obj (op U) := ⟨SSet.stdSimplex.objEquiv.symm θ, hθ⟩
      have h₁ : K.map θ.op (SSet.yonedaEquiv τ) = (t.app _ b).1.1 := by
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op U)) b)
        exact (SSet.yonedaEquiv_naturality θ τ).trans ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg (τ.app _) (SSet.yonedaEquiv_map θ)))
      have h₂ : (nerve (SingleObj Γ)).map θ.op x = (t.app _ b).1.2 := by
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op U)) b).symm
        exact (SSet.yonedaEquiv_naturality θ y).trans ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg (y.app _) (SSet.yonedaEquiv_map θ)))
      rw [h₁, h₂]
      exact (t.app _ b).2
    have hpair : ∀ (τ : Δ[m] ⟶ K), ∂Δ[m].ι ≫ τ = t ≫ E.ι ≫ fst K (nerve (SingleObj Γ)) →
        ∀ (a b : Fin (m + 1)) (h : a ≤ b), (∃ c, c ≠ a ∧ c ≠ b) →
          pathArrow (SSet.yonedaEquiv.symm
              (K.map (pair (Y := ⦋m⦌) a b h).op (SSet.yonedaEquiv τ))) =
            pathArrow (l (arrow (X := op ⦋m⦌) x h)⁻¹) := by
      rintro τ hτ a b h ⟨c, hca, hcb⟩
      refine Eq.trans ?_ ((hbd τ hτ (pair (Y := ⦋m⦌) a b h) ?_).2 (0 : Fin 2) 1 (Fin.zero_le _))
      · refine congrArg (fun w => pathArrow (SSet.yonedaEquiv.symm w)) ?_
        change _ = K.map _ (K.map _ _)
        rw [← Functor.map_comp_apply]
        refine congrArg (fun k : ⦋1⦌ ⟶ ⦋m⦌ => K.map k.op (SSet.yonedaEquiv τ)) ?_
        ext i
        fin_cases i <;> rfl
      · intro hsurj
        obtain ⟨i, hi⟩ := hsurj c
        fin_cases i
        exacts [hca hi.symm, hcb hi.symm]
    have hpoint : ∀ (τ : Δ[m] ⟶ K), ∂Δ[m].ι ≫ τ = t ≫ E.ι ≫ fst K (nerve (SingleObj Γ)) →
        1 ≤ m → ∀ a : Fin (m + 1), SSet.NerveMaps.vertex (A := K) (X := op ⦋m⦌)
          (SSet.yonedaEquiv τ) a = s := by
      intro τ hτ hm a
      obtain ⟨c, hc⟩ : ∃ c : Fin (m + 1), c ≠ a := by
        have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
        exact exists_ne a
      refine Eq.trans ?_ (hvertex ⟨_, hbd τ hτ (SimplexCategory.const ⦋0⦌ ⦋m⦌ a) fun hsurj => ?_⟩)
      · rfl
      · obtain ⟨i, hi⟩ := hsurj c
        exact hc hi.symm
    rcases m with _ | _ | _ | m
    · refine ⟨SSet.const s, SSet.boundary.hom_ext₀, fun a => ?_, fun a b h => ?_⟩
      · exact (Functor.map_comp_apply _ _ _ _).symm.trans
          (congrArg (fun k : ⦋0⦌ ⟶ ⦋0⦌ => K.map k.op s) (Subsingleton.elim _ (𝟙 _))
            |>.trans (Functor.map_id_apply _ _ _))
      · obtain rfl : a = b := Subsingleton.elim (α := Fin 1) a b
        rw [SSet.NerveMaps.arrow_self, inv_one, ← hone]
        refine congrArg (fun w => pathArrow (SSet.yonedaEquiv.symm w)) ?_
        exact (Functor.map_comp_apply _ _ _ _).symm.trans
          (congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => K.map k.op s) (Subsingleton.elim _ _))
    · let τ := l (arrow (X := op ⦋1⦌) x (Fin.zero_le (1 : Fin 2)))⁻¹
      have hτ : ∂Δ[1].ι ≫ τ = t ≫ E.ι ≫ fst K (nerve (SingleObj Γ)) := by
        refine SSet.boundary.hom_ext fun j => ?_
        rw [SSet.boundary.ι_ι_assoc]
        refine SSet.yonedaEquiv.injective (Eq.trans ?_ (Eq.symm
          (hvertex (SSet.yonedaEquiv (SSet.boundary.ι j ≫ t)))))
        fin_cases j
        · exact (congrArg SSet.yonedaEquiv ((congrArg (· ≫ τ) SSet.stdSimplex.δ_zero_eq_const).trans
            (hl _ 1))).trans (SSet.yonedaEquiv_const s)
        · exact (congrArg SSet.yonedaEquiv ((congrArg (· ≫ τ) SSet.stdSimplex.δ_one_eq_const).trans
            (hl _ 0))).trans (SSet.yonedaEquiv_const s)
      refine ⟨τ, hτ, hpoint τ hτ le_rfl, fun a b h => ?_⟩
      by_cases hab : a = b
      · subst hab
        exact hpair τ hτ a a h (by
          obtain ⟨c, hc⟩ := exists_ne (α := Fin 2) a
          exact ⟨c, hc, hc⟩)
      · obtain ⟨rfl, rfl⟩ : (a : Fin 2) = 0 ∧ (b : Fin 2) = 1 :=
          (by decide : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 ∧ b = 1) a b h hab
        refine congrArg pathArrow (Eq.trans ?_ (Equiv.symm_apply_apply SSet.yonedaEquiv τ))
        refine congrArg SSet.yonedaEquiv.symm ?_
        rw [show pair (Y := ⦋1⦌) (0 : Fin 2) 1 h = 𝟙 _ from by ext i; fin_cases i <;> rfl,
          op_id]
        exact Functor.map_id_apply _ _ _
    · choose e he hcls using fun j : Fin 3 => hedge (SSet.yonedaEquiv (SSet.boundary.ι j ≫ t))
      have hxj : ∀ j : Fin 3, ((SSet.yonedaEquiv (SSet.boundary.ι j ≫ t) :
          (E : SSet.{0}) _⦋1⦌)).1.2 = (nerve (SingleObj Γ)).δ j x := fun j => by
        refine ((SSet.yonedaEquiv_comp _ p).symm.trans (congrArg SSet.yonedaEquiv ?_)).trans
          (SSet.stdSimplex.yonedaEquiv_δ_comp y j)
        rw [Category.assoc, sq.w, SSet.boundary.ι_ι_assoc]
      obtain ⟨T⟩ := Canon.PathGroupoid.nonempty_compStruct (a := e 2) (b := e 0) (c := e 1) (by
        rw [hcls, hcls, hcls, hc, hxj, hxj, hxj, ← mul_inv_rev]
        refine congrArg (fun g => cls (L g⁻¹)) ?_
        exact SSet.NerveMaps.arrow_mul (X := op ⦋2⦌) x (a := (0 : Fin 3)) (b := 1) (c := 2)
          (by decide) (by decide))
      let τ := SSet.yonedaEquiv.symm T.simplex
      have hτ : ∂Δ[2].ι ≫ τ = t ≫ E.ι ≫ fst K (nerve (SingleObj Γ)) := by
        refine SSet.boundary.hom_ext fun j => ?_
        rw [SSet.boundary.ι_ι_assoc]
        refine SSet.yonedaEquiv.injective (Eq.trans ?_ ((he j).trans
          (SSet.yonedaEquiv_comp (SSet.boundary.ι j ≫ t) (E.ι ≫ fst K _)).symm))
        rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
        fin_cases j
        exacts [T.d₀, T.d₁, T.d₂]
      exact ⟨τ, hτ, hpoint τ hτ (by omega), fun a b h => hpair τ hτ a b h
        ((by decide : ∀ a b : Fin 3, ∃ c, c ≠ a ∧ c ≠ b) a b)⟩
    · obtain ⟨τ, hτ⟩ := hK (m + 3) (by omega) (t ≫ E.ι ≫ fst K (nerve (SingleObj Γ)))
      refine ⟨τ, hτ, hpoint τ hτ (by omega), fun a b h => hpair τ hτ a b h ?_⟩
      by_contra h'
      have hc : ∀ i : ℕ, i < 3 → i = a.val ∨ i = b.val := fun i hi => by
        by_contra hne
        exact h' ⟨⟨i, by omega⟩, fun e => hne (Or.inl (congrArg Fin.val e)),
          fun e => hne (Or.inr (congrArg Fin.val e))⟩
      have := hc 0 (by omega)
      have := hc 1 (by omega)
      have := hc 2 (by omega)
      omega
  -- a section
  have := hp (⊥ : (nerve (SingleObj Γ)).Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq ((SSet.Subcomplex.isInitialBot).to (E : SSet.{0}))
      (⊥ : (nerve (SingleObj Γ)).Subcomplex).ι p (𝟙 _) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  have hsec : ∀ (U : SimplexCategoryᵒᵖ) (w : (nerve (SingleObj Γ)).obj U),
      (sq.lift.app U w).1.2 = w := fun U w =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right U) w :)
  refine ⟨sq.lift ≫ E.ι ≫ fst K (nerve (SingleObj Γ)), hvertex _, fun γ => ?_⟩
  obtain ⟨e, he, hcl⟩ := hedge (sq.lift.app (op ⦋1⦌) (ComposableArrows.mk₁
    (show SingleObj.star Γ ⟶ SingleObj.star Γ from γ)))
  erw [hsec] at hcl
  rw [hL]
  exact (congrArg (fun w => pathArrow (SSet.yonedaEquiv.symm w)) he.symm).trans
    ((pathArrow_eq_iff_cls_eq _ _).2 hcl)

end HigherCat

end
