import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.InfinityCat.Rectification.FibreTransport
import Canon.InfinityCat.LeftModuleObject
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.SSet.HomotopyEdge
import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# CoCartesian arrows over marked arrows of the base

For a map `p : C ⟶ S` and a family `m` of arrows of `S` with ends at their indices, the
coCartesian arrows of `C` over the marked arrows of their ends generalise the two actions of a
monoidal infinity-category on itself.  Their end is an inner fibration, and on each fibre an
isofibration.

## Main results

* `InfinityCat.markedArrows.innerFibration_target`
* `InfinityCat.markedArrows.isIsofibration_fibreMap`
* `InfinityCat.markedArrows.isCoCartesianEdge_target`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed SSet

namespace InfinityCat

variable {C : SSet.{u}} {D : Type u} [Category.{0} D]

/-- A map carries coCartesian edges to coCartesian edges as soon as every edge of the base has,
out of every vertex over its source, a coCartesian lift that it carries to a coCartesian edge. -/
theorem isCoCartesianEdge_app_of_exists_lift {X S : SSet.{u}} [Quasicategory S] {p : C ⟶ S}
    (hp : InnerFibration p) {q : X ⟶ nerve D} (hq : InnerFibration q) (F : X ⟶ C)
    (hlift : ∀ (x : X _⦋0⦌) (f : (nerve D) _⦋1⦌), (nerve D).δ 1 f = q.app _ x →
      ∃ e, X.δ 1 e = x ∧ q.app _ e = f ∧ IsCoCartesianEdge q e ∧
        IsCoCartesianEdge p (F.app _ e))
    {e : X _⦋1⦌} (he : IsCoCartesianEdge q e) : IsCoCartesianEdge p (F.app _ e) := by
  have := hq
  have : Quasicategory X := quasicategory_of_innerFibration q
  have := hp
  have : Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨e₀, h₁, h₂, h₃, h₄⟩ := hlift _ (q.app _ e) (δ_naturality_apply q 1 e).symm
  obtain ⟨-, s, -, hs, hsi⟩ := IsCoCartesianEdge.exists_comparison (p := q)
    (e := Edge.mk e₀ h₁ rfl) h₃ (e₁ := Edge.mk' e) he h₂
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hs
  have hsi' := LocalizationExistence.isInvertibleEdge_app F
    ((SSet.isInvertibleEdge_iff_isIso_homMk s).2 hsi)
  rw [show F.app _ e = C.δ 1 (c.map F).simplex from (c.map F).d₁.symm]
  refine IsCoCartesianEdge.long_of_triangle hp _ ?_ ?_
  · rw [(c.map F).d₂]
    exact h₄
  · rw [(c.map F).d₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hp _ hsi'

variable (p : C ⟶ nerve D)
  (m : nerve D ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D))

/-- The coCartesian arrows of `C` over the marked arrows of the images of their ends. -/
noncomputable def markedArrows : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  coCartesianArrows p ⊓
    { obj := fun Δ => {h | ((ihom (Δ[1] : SSet.{u})).map p).app Δ h =
        (arrowEnd C 1 ≫ p ≫ m).app Δ h}
      map := fun {U V} f h hh => by
        change ((ihom (Δ[1] : SSet.{u})).map p).app V _ = _
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
        exact congrArg _ hh }

namespace markedArrows

/-- The end of a marked arrow. -/
noncomputable abbrev target : (markedArrows p m : SSet.{u}) ⟶ C :=
  (markedArrows p m).ι ≫ arrowEnd C 1

variable {p m}

/-- Families of coCartesian arrows over marked arrows are families of marked arrows. -/
theorem range_le {Y : SSet.{u}} (k : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₁ : k ≫ (ihom (Δ[1] : SSet.{u})).map p = (k ≫ arrowEnd C 1) ≫ p ≫ m)
    (h₂ : ∀ y : Y _⦋0⦌, IsCoCartesianEdge p (ihomEdge (k.app _ y))) :
    Subcomplex.range k ≤ markedArrows p m := by
  refine le_inf (range_le_fullSubcomplex k h₂) ?_
  rintro Δ _ ⟨y, rfl⟩
  exact congrArg (fun φ => φ.app Δ y) h₁

/-- Marked arrows lie over the marked arrows. -/
theorem ι_map : (markedArrows p m).ι ≫ (ihom (Δ[1] : SSet.{u})).map p = target p m ≫ p ≫ m := by
  ext Δ x
  exact x.2.2

/-- The vertices of the marked arrows are coCartesian edges. -/
theorem isCoCartesianEdge_vertex (x : (markedArrows p m : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge p (ihomEdge x.1) :=
  (vertex_mem_fullSubcomplex_iff _).1 x.2.1

/-- An edge of marked arrows whose start is coCartesian has a coCartesian end. -/
theorem isCoCartesianEdge_target (hp : InnerFibration p)
    {e : (markedArrows p m : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge p (((markedArrows p m).ι ≫ arrowEnd C 0).app _ e)) :
    IsCoCartesianEdge p ((target p m).app _ e) := by
  let k : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    SSet.yonedaEquiv.symm e ≫ (markedArrows p m).ι
  have hk : ∀ i : Fin 2, ((markedArrows p m).ι ≫ arrowEnd C i).app _ e =
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ uncurry k) :=
    fun i => by
      rw [lift_const_uncurry, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hv : ∀ w : (Δ[1] : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const w) ≫ uncurry k)) := fun w => by
    rw [← ihomEdge_app]
    exact isCoCartesianEdge_vertex ((SSet.yonedaEquiv.symm e).app _ w)
  rw [hk 1]
  exact isCoCartesianEdge_square hp _ (hk 0 ▸ he) (hv _) (hv _)

variable (hm : m ≫ arrowEnd (nerve D) 1 = 𝟙 _)
include hm

/-- The end of the marked arrows is an inner fibration. -/
theorem innerFibration_target [InnerFibration p] : InnerFibration (target p m) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {g t} sq => ?_⟩
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_arrows_inner (q := p) _
    (innerAnodyneExtensions.horn_ι h0 hn)
    (uncurry (g ≫ (markedArrows p m).ι)) t (uncurry (t ≫ p ≫ m))
    (by rw [lift_const_uncurry, Category.assoc]; exact sq.w)
    (by
      rw [← uncurry_natural_right, Category.assoc, ι_map, ← Category.assoc g, sq.w,
        Category.assoc, uncurry_natural_left])
    (by rw [lift_const_uncurry, Category.assoc, Category.assoc, hm, Category.comp_id])
  have hend : curry l ≫ arrowEnd C 1 = t := by rw [curry_arrowEnd, hl₂]
  have hle : Subcomplex.range (curry l) ≤ markedArrows p m :=
    range_le (curry l) (by rw [hend, ← curry_natural_right, hl₃, curry_uncurry]) fun y => by
      have hy : y ∈ (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        rw [horn_obj_zero]; trivial
      have e : (curry l).app _ y =
          ((Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι ≫ curry l).app _ ⟨y, hy⟩ := rfl
      rw [e, ← curry_natural_left, hl₁, curry_uncurry]
      exact isCoCartesianEdge_vertex (g.app _ ⟨y, hy⟩)
  refine ⟨⟨⟨Subcomplex.lift (curry l) hle, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (markedArrows p m).ι, Category.assoc, Subcomplex.lift_ι,
      ← curry_natural_left, hl₁, curry_uncurry]
  · rw [← Category.assoc, Subcomplex.lift_ι, hend]

/-- On the fibre over a vertex of the base the end of the marked arrows is an isofibration, if
arrows with coCartesian start are coCartesian over the base. -/
theorem isIsofibration_fibreMap (hp : IsCoCartesianFibration p) {q : (markedArrows p m : SSet.{u}) ⟶ nerve D}
    (hq : IsCoCartesianFibration q) (h : target p m ≫ p = q)
    (hco : ∀ e, IsCoCartesianEdge p (((markedArrows p m).ι ≫ arrowEnd C 0).app _ e) →
      IsCoCartesianEdge q e) (s : (nerve D) _⦋0⦌) :
    IsIsofibration (fibreMap (target p m) h s) := by
  have := hp.1
  have := hq.1
  have : Quasicategory C := quasicategory_of_innerFibration p
  have hT := innerFibration_target (p := p) hm
  refine ⟨quasicategory_fibre q s, quasicategory_fibre p s, ⟨?_⟩, fun x y f hf => ?_⟩
  · rintro _ _ _ ⟨i, h0, hn⟩
    refine ⟨fun {g t} sq => ?_⟩
    have := mem_innerFibrations (target p m) _
      (horn_ι_mem_innerHornInclusions (i := i) h0 hn)
    have sq' : CommSq (g ≫ (fibre q s).ι) (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι (target p m)
        (t ≫ (fibre p s).ι) := ⟨by
      have e := congrArg (· ≫ (fibre p s).ι) sq.w
      simp only [Category.assoc, fibreMap, Subcomplex.lift_ι] at e
      exact (Category.assoc _ _ _).trans e⟩
    have hs : sq'.lift ≫ q = SSet.const s := by
      refine (congrArg (sq'.lift ≫ ·) h.symm).trans ?_
      rw [← Category.assoc, sq'.fac_right, Category.assoc, fibre_ι_comp, comp_const]
    refine ⟨⟨⟨Subcomplex.lift sq'.lift (range_le_fibre q s _ hs), ?_, ?_⟩⟩⟩
    · rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
    · rw [← cancel_mono (fibre p s).ι, Category.assoc, fibreMap, Subcomplex.lift_ι,
        ← Category.assoc, Subcomplex.lift_ι, sq'.fac_right]
  -- the arrow, the edge at its end and the square in the base
  let α : (Δ[1] : SSet.{u}) ⟶ C :=
    lift (𝟙 _) (SSet.const x.1.1) ≫ (ihom.ev (Δ[1] : SSet.{u})).app C
  let ε : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm f.edge.1
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  let K := uncurry (ε ≫ p ≫ m)
  let B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] := lift (snd _ _) (fst _ _)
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
  have hfs : (fibre p s).ι ≫ p = SSet.const s := fibre_ι_comp p s
  have hεs : ε ≫ p = SSet.const s := by
    have e : ε = SSet.yonedaEquiv.symm f.edge ≫ (fibre p s).ι := by
      rw [SSet.yonedaEquiv_symm_comp]; rfl
    rw [e, Category.assoc, hfs, comp_const]
  have hxs : (target p m).app _ x.1 = ε.app _ (v 0) := by
    rw [yonedaEquiv_symm_app_zero]
    exact (congrArg Subtype.val f.src_eq).symm
  have hK : lift (SSet.const (v 1)) (𝟙 _) ≫ K = ε ≫ p := by
    rw [lift_const_uncurry, Category.assoc, Category.assoc, hm, Category.comp_id]
  have hα : α ≫ p = lift (𝟙 _) (SSet.const (v 0)) ≫ K := by
    have e₁ := congrArg (fun g => g.app _ x.1) (ι_map (p := p) (m := m))
    have e₂ : lift (𝟙 _) (SSet.const (v 0)) ≫ K =
        lift (𝟙 _) (SSet.const ((ε ≫ p ≫ m).app _ (v 0))) ≫
          (ihom.ev (Δ[1] : SSet.{u})).app (nerve D) := by
      rw [show K = uncurry (ε ≫ p ≫ m) from rfl, uncurry_eq, lift_whiskerLeft_assoc,
        SSet.const_comp]
    rw [e₂, Category.assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc, SSet.const_comp]
    refine congrArg (fun w => lift (𝟙 _) (SSet.const w) ≫ _) (e₁.trans ?_)
    exact congrArg (fun w => (p ≫ m).app _ w) hxs
  have hKdef : K = uncurry (ε ≫ p ≫ m) := rfl
  clear_value K
  let z : (nerve D) _⦋0⦌ := (m ≫ arrowEnd _ 0).app _ s
  have hz : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (v 0)) ≫ B ≫ K = SSet.const z := by
    rw [hKdef, ← Category.assoc, hBr, lift_const_uncurry, Category.assoc, Category.assoc,
      reassoc_of% hεs, SSet.const_comp]
  let ε' : (Δ[1] : SSet.{u}) ⟶ C := SSet.const (α.app _ (v 0))
  have hε'p : ε' ≫ p = lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (v 0)) ≫ B ≫ K := by
    rw [hz, SSet.const_comp]
    clear_value z
    have a₁ : p.app _ (α.app _ (v 0)) =
        K.app _ (v 0, (SSet.const (v 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app _ (v 0)) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hα _) (v 0)
    have a₂ : K.app _ ((SSet.const (v 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app _ (v 0), v 0) =
        (SSet.const z : (Δ[1] : SSet.{u}) ⟶ nerve D).app _ (v 0) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hz _) (v 0)
    rw [hc] at a₁ a₂
    exact congrArg SSet.const (a₁.trans (a₂.trans (hc z (v 0))))
  have hε'inv : C.IsInvertibleEdge (SSet.yonedaEquiv ε') := by
    rw [SSet.yonedaEquiv_const_one]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  obtain ⟨l, hlp, hl₀, hlε', hl₁⟩ := exists_lift_arrow_square (q := p) α (B ≫ K) ε' ε
    (by rw [hα, ← Category.assoc, hBl]) (hc _ _) (hxs.symm.trans (hend 1))
    hε'p (by rw [← Category.assoc, hBr, hK]) hε'inv
  -- the edge of marked arrows
  let k : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry (B ≫ l)
  have hk₁ : k ≫ arrowEnd C 1 = ε := by
    rw [curry_arrowEnd, ← Category.assoc, comp_lift, lift_snd, lift_fst, hl₁]
  have hkp : k ≫ (ihom (Δ[1] : SSet.{u})).map p = (k ≫ arrowEnd C 1) ≫ p ≫ m := by
    rw [hk₁, ← curry_natural_right, Category.assoc, hlp, ← Category.assoc,
      show B ≫ B = 𝟙 _ by rw [comp_lift, lift_snd, lift_fst, lift_fst_snd], Category.id_comp, hKdef,
      curry_uncurry]
  have hkv : ∀ i, ihomEdge (k.app _ (v i)) =
      SSet.yonedaEquiv (lift (SSet.const (v i)) (𝟙 _) ≫ l) := fun i => by
    rw [ihomEdge_app, uncurry_curry, ← Category.assoc, comp_lift, lift_snd, lift_fst]
  have hαco : IsCoCartesianEdge p (SSet.yonedaEquiv α) := by
    have := isCoCartesianEdge_vertex x.1
    exact this
  have hεco : IsCoCartesianEdge p f.edge.1 := by
    have := quasicategory_fibre p s
    obtain ⟨I⟩ := hf
    exact isCoCartesianEdge_of_isInvertibleEdge hp.1 ((f.map (fibre p s).ι))
      ⟨(I.map (fibre p s).ι).ofEq rfl⟩
  have hε'co : IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (v 0)) ≫ l)) := by
    rw [hlε']
    obtain ⟨I⟩ := hε'inv
    exact isCoCartesianEdge_of_isInvertibleEdge hp.1 (Edge.mk' _) ⟨I.ofEq rfl⟩
  have hvert : ∀ w : (Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p (ihomEdge (k.app _ w)) := by
    intro w
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    fin_cases i
    · exact (hkv 0).symm ▸ hl₀.symm ▸ hαco
    · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, hkv 1]
      exact isCoCartesianEdge_square hp.1 l (hl₀.symm ▸ hαco) hε'co
        (hl₁.symm ▸ (Equiv.apply_symm_apply SSet.yonedaEquiv f.edge.1).symm ▸ hεco)
  let e' : (Δ[1] : SSet.{u}) ⟶ (markedArrows p m : SSet.{u}) :=
    Subcomplex.lift k (range_le k hkp hvert)
  have he't : e' ≫ target p m = ε := by
    rw [← Category.assoc, Subcomplex.lift_ι, hk₁]
  have he'q : e' ≫ q = SSet.const s := by
    refine (congrArg (e' ≫ ·) h.symm).trans ?_
    rw [← Category.assoc e', he't, hεs]
  let E : (Δ[1] : SSet.{u}) ⟶ (fibre q s : SSet.{u}) :=
    Subcomplex.lift e' (range_le_fibre q s _ he'q)
  have hE₀ : (fibre q s : SSet.{u}).δ 1 (SSet.yonedaEquiv E) = x := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    change (curry (B ≫ l)).app _ (v 0) = x.1.1
    have e : SSet.const (v 0) ≫ curry (B ≫ l) =
        (SSet.const x.1.1 : (Δ[0] : SSet.{u}) ⟶ _) := by
      refine uncurry_injective ?_
      rw [uncurry_natural_left, uncurry_curry, uncurry_eq]
      have e₀ : (Δ[1] : SSet.{u}) ◁ (SSet.const (v 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ B ≫ l =
          fst _ _ ≫ α := by
        rw [← hl₀, ← Category.assoc, ← Category.assoc (fst _ _)]
        congr 1
      rw [e₀, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
      congr 1
    exact ((congrArg ((curry (B ≫ l)).app _) (hc (v 0) _).symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app e _) (stdSimplex.obj₀Equiv.symm 0))).trans
      (hc _ _)
  refine ⟨_, Edge.mk (SSet.yonedaEquiv E) hE₀ rfl, ?_, Subtype.ext ?_⟩
  · have hco' : IsCoCartesianEdge q (SSet.yonedaEquiv E).1 := by
      refine hco _ ?_
      have e : ((markedArrows p m).ι ≫ arrowEnd C 0).app _ (SSet.yonedaEquiv E).1 =
          SSet.yonedaEquiv (e' ≫ (markedArrows p m).ι ≫ arrowEnd C 0) :=
        (SSet.yonedaEquiv_comp e' _).symm
      rw [e, ← Category.assoc, Subcomplex.lift_ι, curry_arrowEnd, ← Category.assoc, comp_lift,
        lift_snd, lift_fst]
      exact hε'co
    have := quasicategory_fibre q s
    exact ((isInvertibleEdge_iff_isEquivalenceEdge _).1
      (hq.isInvertibleEdge_fibre _ hco')).map fun I => I.ofEq rfl
  · change (target p m).app _ (SSet.yonedaEquiv e') = f.edge.1
    rw [← SSet.yonedaEquiv_comp, he't, Equiv.apply_symm_apply]

end markedArrows

end InfinityCat
