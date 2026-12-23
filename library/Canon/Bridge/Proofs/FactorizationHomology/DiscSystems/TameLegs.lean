/-
The legs at maps of planes of a cocone on a round model.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.OrbitCells
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.TameClasses

/-!
# Legs at maps of planes

When maps of planes straighten to round ones along tame paths and round families are mapped
faithfully, a cocone on a round model gives a linear functor at every map of planes, that of a
round family near it, and coherent comparisons at all factorisations.

## Main definitions

* `PlaneProducts.Transfer.planeLeg`, `PlaneProducts.Transfer.planeCell`.

## Main results

* `PlaneProducts.Transfer.planeCell_spec`: the comparison through any tame classes.
* `PlaneProducts.Transfer.planeCell_comp`: coherence.
-/

open CategoryTheory Limits MonoidalCategory Canon
open FactorizationHomology.Bridge.DiskFunctor
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe w vC uC uY

/-- The comparison through tame classes, as a rearrangement. -/
theorem spec_rearrange {B Y X : Type*} [Category B] [Category Y] [Category X] {Λ : B ⥤ X ⥤ Y}
    {x : X} {b₀ b₁ b₂ b₃ b₄ : B} {t : b₀ ⟶ b₁} {p : b₁ ⟶ b₂} {o : b₂ ⟶ b₃} {z : b₃ ⟶ b₄}
    {m₀ m₁ m₂ m₂' m₃ : Y} {ci : (Λ.obj b₁).obj x ⟶ m₀} {ch : m₀ ⟶ (Λ.obj b₁).obj x}
    {li : m₀ ⟶ m₁} {lu : m₁ ⟶ m₂} {lu' : m₀ ⟶ m₂'} {li' : m₂' ⟶ m₂} {lp : m₂ ⟶ m₃}
    {le : m₂' ⟶ m₃} {cu : m₂' ⟶ (Λ.obj b₂).obj x} {c : m₃ ⟶ (Λ.obj b₃).obj x}
    (hci : ci ≫ ch = 𝟙 _) (hn : li ≫ lu = lu' ≫ li') (he : li' ≫ lp = le)
    (h₁ : ch ≫ (Λ.map p).app x = lu' ≫ cu) (h₂ : le ≫ c = cu ≫ (Λ.map o).app x) :
    ((Λ.map t).app x ≫ ci ≫ li) ≫ lu ≫ lp ≫ c ≫ (Λ.map z).app x =
      (Λ.map (t ≫ p ≫ o ≫ z)).app x := by
  simp only [Category.assoc, Functor.map_comp, NatTrans.comp_app]
  rw [reassoc_of% hn, reassoc_of% he, reassoc_of% h₂, ← reassoc_of% h₁, reassoc_of% hci]

/-- Coherence of comparisons, as a rearrangement. -/
theorem comp_rearrange {Y : Type*} [Category Y] {n₀ n₁ n₂ n₂' n₃ n₄ n₅ n₆ n₇ n₈ n₉ : Y}
    {ka : n₀ ⟶ n₁} {kb : n₁ ⟶ n₂} {id₁ : n₂ ⟶ n₂} {fb : n₂ ⟶ n₃} {cd : n₃ ⟶ n₄} {z₁ : n₄ ⟶ n₄}
    {l₁ : n₁ ⟶ n₄} {fa : n₄ ⟶ n₅} {ce : n₅ ⟶ n₆} {z₂ : n₆ ⟶ n₆} {l₂ : n₀ ⟶ n₆} {kc : n₀ ⟶ n₇}
    {id₂ : n₇ ⟶ n₇} {fc : n₇ ⟶ n₈} {cc : n₈ ⟶ n₉} {z₃ : n₉ ⟶ n₆} {mc : n₇ ⟶ n₂}
    {mc' : n₈ ⟶ n₂'} {fd : n₃ ⟶ n₂'} {cd' : n₂' ⟶ n₅} (A₁ : kb ≫ id₁ ≫ fb ≫ cd ≫ z₁ = l₁)
    (A₂ : ka ≫ l₁ ≫ fa ≫ ce ≫ z₂ = l₂) (A₃ : kc ≫ id₂ ≫ fc ≫ cc ≫ z₃ = l₂)
    (h₁ : id₁ = 𝟙 n₂) (h₁' : z₁ = 𝟙 n₄) (h₂ : z₂ = 𝟙 n₆) (h₃ : id₂ = 𝟙 n₇)
    (B : cc ≫ z₃ = mc' ≫ cd' ≫ ce) (N : fc ≫ mc' = mc ≫ fb ≫ fd) (hn : fd ≫ cd' = cd ≫ fa)
    (hm : Mono (fb ≫ fd ≫ cd' ≫ ce)) : ka ≫ kb = kc ≫ mc := by
  subst h₁ h₁' h₂ h₃
  simp only [Category.id_comp, Category.comp_id] at A₁ A₂ A₃
  rw [← cancel_mono (fb ≫ fd ≫ cd' ≫ ce)]
  simp only [Category.assoc]
  rw [← reassoc_of% N, ← B, A₃, reassoc_of% hn, reassoc_of% A₁]
  exact A₂

/-- Naturality of comparisons, as a rearrangement. -/
theorem natural_rearrange {Y : Type*} [Category Y] {b₀ b₁ b₂ n₀ n₁ n₂ n₃ n₄ : Y} {v : b₀ ⟶ b₁}
    {t : b₁ ⟶ b₂} {vt : b₀ ⟶ b₂} {K' : b₁ ⟶ n₂} {K : b₀ ⟶ n₀} {u : n₀ ⟶ n₁} {fp : n₁ ⟶ n₂}
    {fq : n₂ ⟶ n₃} {fpq : n₁ ⟶ n₃} {c : n₃ ⟶ n₄} {z : n₄ ⟶ b₂} {e : n₂ ⟶ n₂} (hvt : vt = v ≫ t)
    (he : e = 𝟙 n₂)
    (A' : K' ≫ e ≫ fq ≫ c ≫ z = t) (A : K ≫ u ≫ fpq ≫ c ≫ z = vt) (hf : fpq = fp ≫ fq)
    (hm : Mono (fq ≫ c)) [IsIso z] : v ≫ K' = K ≫ u ≫ fp := by
  subst hvt he hf
  simp only [Category.id_comp] at A'
  rw [← cancel_mono (fq ≫ c), ← cancel_mono z]
  simp only [Category.assoc] at A ⊢
  rw [A', A]

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} {D : PlaneModel P} {A : Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier]

namespace PlaneProducts.Transfer

variable {L : F.LinearStructure k} {Q : PlaneProducts F D A.carrier}
  {E : PresentableLinearCategory.{w, w, w + 1} k}
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {M : C} {R : RoundModel.{vC, uC, uY} D M}
  {σ : DiscSystem.Cocone R.system A.carrier E.carrier k} {hQ : Q.IsUniversal L}
  (T : Transfer σ hQ)
  {tame : ∀ r (f g : (D.obj r).1 ⟶ M), Path f g → Prop}
  {tamePlanes : ∀ s r (a b : (D.obj s).1 ⟶ (D.obj r).1), Path a b → Prop}
  (hS : R.Straightening hC tame tamePlanes)
  (hSelf : ∀ n, (RoundModel.self D n).Straightening hC (fun s => tamePlanes s n) tamePlanes)
  {q s r : ℕ}

/-- The linear functor at a map of planes. -/
def planeLeg (g : (D.obj r).1 ⟶ M) : F.obj (D.obj r) ⥤ E.carrier :=
  (orbitLeg σ hQ r).obj ⟨RoundModel.round hS g⟩

theorem isLinearLeg_planeLeg (g : (D.obj r).1 ⟶ M) :
    L.IsLinearLeg (planeLeg (σ := σ) (hQ := hQ) hS g) :=
  isLinearLeg_legObj σ hQ _

include hSelf in
/-- The composite of chosen classes lifts to families. -/
theorem exists_planeLift (a : (D.obj s).1 ⟶ (D.obj r).1) {g : (D.obj r).1 ⟶ M}
    {h : (D.obj s).1 ⟶ M} (w : a ≫ g = h) :
    ∃ t : FundamentalGroupoid.mk (RoundModel.round hS h) ⟶ FundamentalGroupoid.mk
        (R.system.pre (RoundModel.round (hSelf r) a) (RoundModel.round hS g)),
      RoundModel.roundClass hS h ≫ (FundamentalGroupoid.map (R.map s)).map t =
        R.compose hC (RoundModel.roundClass (hSelf r) a) (RoundModel.roundClass hS g) w rfl :=
  RoundModel.exists_lift_class hS (RoundModel.isTameClass_roundClass hS h)
    (RoundModel.isTameClass_compClass hS w _ (RoundModel.isTameClass_roundClass (hSelf r) a)
      (RoundModel.isTameClass_roundClass hS g))

/-- The comparison of the linear functors at a factorisation of maps of planes. -/
def planeCell (a : (D.obj s).1 ⟶ (D.obj r).1) {g : (D.obj r).1 ⟶ M} {h : (D.obj s).1 ⟶ M}
    (w : a ≫ g = h) :
    planeLeg (σ := σ) (hQ := hQ) hS h ≅
      (F.map (D.obj s) (D.obj r)).obj ⟨a⟩ ⋙ planeLeg (σ := σ) (hQ := hQ) hS g :=
  (orbitLeg σ hQ s).mapIso (asIso (exists_planeLift hS hSelf a w).choose) ≪≫
    (T.cell (RoundModel.round (hSelf r) a) (RoundModel.round hS g)).symm ≪≫
      Functor.isoWhiskerRight ((F.map (D.obj s) (D.obj r)).mapIso
        (asIso (RoundModel.roundClass (hSelf r) a)).symm) _

theorem planeCell_app (a : (D.obj s).1 ⟶ (D.obj r).1) {g : (D.obj r).1 ⟶ M}
    {h : (D.obj s).1 ⟶ M} (w : a ≫ g = h) (x : F.obj (D.obj s)) :
    (T.planeCell hS hSelf a w).hom.app x =
      ((orbitLeg σ hQ s).map (exists_planeLift hS hSelf a w).choose).app x ≫
        (T.cell (RoundModel.round (hSelf r) a) (RoundModel.round hS g)).inv.app x ≫
          (planeLeg (σ := σ) (hQ := hQ) hS g).map (((F.map (D.obj s) (D.obj r)).map
            (inv (RoundModel.roundClass (hSelf r) a))).app x) :=
  rfl

/-- The comparison, through any tame classes to a configuration and a round map. -/
theorem planeCell_spec (hR : ∀ r, (FundamentalGroupoid.map (R.map r)).Faithful)
    (a : (D.obj s).1 ⟶ (D.obj r).1) {g : (D.obj r).1 ⟶ M} {h : (D.obj s).1 ⟶ M} (w : a ≫ g = h)
    {y : R.system.Y r} (u : FundamentalGroupoid.mk (RoundModel.round hS g) ⟶ ⟨y⟩)
    {c : DiscConfiguration s r} (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk (D.hom c))
    (hp : IsTameClass (tamePlanes s r) p) {z : R.system.Y s} (hz : R.system.pre c y = z)
    (v : FundamentalGroupoid.mk (RoundModel.round hS h) ⟶ ⟨z⟩)
    (hv : RoundModel.roundClass hS h ≫ (FundamentalGroupoid.map (R.map s)).map v =
      R.compose hC p (RoundModel.roundClass hS g ≫ (FundamentalGroupoid.map (R.map r)).map u) w hz)
    (x : F.obj (D.obj s)) :
    (T.planeCell hS hSelf a w).hom.app x ≫
        ((orbitLeg σ hQ r).map u).app (((F.map (D.obj s) (D.obj r)).obj ⟨a⟩).obj x) ≫
          ((orbitLeg σ hQ r).obj ⟨y⟩).map (((F.map (D.obj s) (D.obj r)).map p).app x) ≫
            (T.cell c y).hom.app x ≫
              ((orbitLeg σ hQ s).map (eqToHom (congrArg FundamentalGroupoid.mk hz))).app x =
      ((orbitLeg σ hQ s).map v).app x := by
  let G := (F.map (D.obj s) (D.obj r))
  let c₀ := RoundModel.round (hSelf r) a
  let p₀ := RoundModel.roundClass (hSelf r) a
  let t := (exists_planeLift hS hSelf a w).choose
  obtain ⟨e, he⟩ := RoundModel.exists_lift_class (hSelf r)
    (RoundModel.isTameClass_roundClass (hSelf r) a) hp
  have he' : inv p₀ ≫ p = (FundamentalGroupoid.map D.hom).map e :=
    (IsIso.inv_comp_eq p₀).2 he.symm
  have hfaith := hR s
  let o := (FundamentalGroupoid.map ((R.system.orbitMap y).toMap s)).map e
  have hvt : v = t ≫ (R.system.preFunctor c₀).map u ≫ o ≫
      eqToHom (congrArg FundamentalGroupoid.mk hz) := by
    refine (FundamentalGroupoid.map (R.map s)).map_injective ?_
    refine (cancel_epi (RoundModel.roundClass hS h)).1 ?_
    refine hv.trans (((congrArg (fun b => R.compose hC b _ w hz) he.symm).trans
      (RoundModel.compose_natural p₀ _ w u e hz).symm).trans ?_)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((FundamentalGroupoid.map (R.map s)).map_comp t _)).symm
    exact (congrArg (· ≫ _) (exists_planeLift hS hSelf a w).choose_spec.symm).trans
      (Category.assoc _ _ _)
  subst hvt
  have h₁ := congr_app (T.cell_natural c₀ u) x
  have h₂ := congr_app (T.cell_natural_config (c := c₀) (c' := c) e y) x
  rw [planeCell_app]
  exact spec_rearrange (Λ := orbitLeg σ hQ s) (congr_app (T.cell c₀ _).inv_hom_id x)
    (((orbitLeg σ hQ r).map u).naturality ((G.map (inv p₀)).app x))
    (((orbitLeg σ hQ r).obj ⟨y⟩).map_comp _ _ |>.symm.trans
      (congrArg ((orbitLeg σ hQ r).obj ⟨y⟩).map
        ((congr_app (G.map_comp (inv p₀) p) x).symm.trans
          (congrArg (fun b => (G.map b).app x) he'))))
    h₁ h₂

/-- The comparisons are coherent. -/
theorem planeCell_comp (hR : ∀ r, (FundamentalGroupoid.map (R.map r)).Faithful)
    (a : (D.obj q).1 ⟶ (D.obj s).1) (b : (D.obj s).1 ⟶ (D.obj r).1)
    (c : (D.obj q).1 ⟶ (D.obj r).1) {g : (D.obj r).1 ⟶ M} {g' : (D.obj s).1 ⟶ M}
    {h : (D.obj q).1 ⟶ M} (hc : a ≫ b = c) (w : b ≫ g = g') (v : a ≫ g' = h) (v' : c ≫ g = h)
    (x : F.obj (D.obj q)) :
    (T.planeCell hS hSelf a v).hom.app x ≫
        (T.planeCell hS hSelf b w).hom.app (((F.map (D.obj q) (D.obj s)).obj ⟨a⟩).obj x) =
      (T.planeCell hS hSelf c v').hom.app x ≫
        (planeLeg (σ := σ) (hQ := hQ) hS g).map ((F.mapComp a b c hc).hom.app x) := by
  let y := RoundModel.round hS g
  let u := RoundModel.roundClass hS g
  let d := RoundModel.round (hSelf r) b
  let β := RoundModel.roundClass (hSelf r) b
  let e := RoundModel.round (hSelf s) a
  let α := RoundModel.roundClass (hSelf s) a
  have hα := RoundModel.isTameClass_roundClass (hSelf s) a
  have hβ := RoundModel.isTameClass_roundClass (hSelf r) b
  have hu : u = u ≫ (FundamentalGroupoid.map (R.map r)).map (𝟙 (FundamentalGroupoid.mk y)) :=
    ((congrArg (u ≫ ·) ((FundamentalGroupoid.map (R.map r)).map_id _)).trans
      (Category.comp_id u)).symm
  obtain ⟨t₁, ht₁⟩ := exists_planeLift hS hSelf b w
  obtain ⟨t₂, ht₂⟩ := RoundModel.exists_lift_class hS (RoundModel.isTameClass_roundClass hS h)
    (RoundModel.isTameClass_compClass hS v ((R.map_pre e (R.system.pre d y)).symm) hα
      (RoundModel.isTameClass_compClass hS w ((R.map_pre d y).symm) hβ
        (RoundModel.isTameClass_roundClass hS g)))
  let γ := (RoundModel.self D r).compose hC α β hc rfl
  have hγ : IsTameClass (tamePlanes q r) γ :=
    RoundModel.isTameClass_compClass (hSelf r) hc _ hα hβ
  have A₁ := fun z => T.planeCell_spec hS hSelf hR b w (𝟙 _) β hβ rfl t₁
    (ht₁.trans (congrArg (fun m => R.compose hC β m w rfl) hu)) z
  have A₂ := T.planeCell_spec hS hSelf hR a v t₁ α hα rfl t₂
    (ht₂.trans (congrArg (fun m => R.compose hC α m v rfl) ht₁.symm)) x
  have A₃ := T.planeCell_spec hS hSelf hR c v' (𝟙 _) γ hγ (R.system.pre_pre e d y).symm t₂
    (ht₂.trans (((RoundModel.compose_assoc α β u hc w v v').symm).trans
      (congrArg (fun m => R.compose hC γ m v' (R.system.pre_pre e d y).symm) hu))) x
  have B := T.cell_comp e d rfl y x
  have N := F.mapComp_compClass (b := b) (b' := D.hom d) α β hc (D.hom_comp e d) x
  let Λ := (orbitLeg σ hQ r).obj ⟨y⟩
  let i : _ ≅ _ := Λ.mapIso (((F.map (D.obj s) (D.obj r)).mapIso (asIso β)).app
    (((F.map (D.obj q) (D.obj s)).obj ⟨a⟩).obj x)) ≪≫
    Λ.mapIso (((F.map (D.obj s) (D.obj r)).obj ⟨D.hom d⟩).mapIso
      (((F.map (D.obj q) (D.obj s)).mapIso (asIso α)).app x)) ≪≫
    (T.cell d y).app (((F.map (D.obj q) (D.obj s)).obj ⟨D.hom e⟩).obj x) ≪≫
    (T.cell e (R.system.pre d y)).app x
  exact comp_rearrange (A₁ _) A₂ A₃ (congr_app ((orbitLeg σ hQ r).map_id _) _)
    (congr_app ((orbitLeg σ hQ s).map_id _) _) (congr_app ((orbitLeg σ hQ q).map_id _) _)
    (congr_app ((orbitLeg σ hQ r).map_id _) _) B
    ((Λ.map_comp _ _).symm.trans
      ((congrArg Λ.map N).trans ((Λ.map_comp _ _).trans (congrArg (_ ≫ ·) (Λ.map_comp _ _)))))
    ((T.cell d y).hom.naturality (((F.map (D.obj q) (D.obj s)).map α).app x))
    (inferInstanceAs (Mono i.hom))

/-- The comparisons follow the classes of paths of both factors. -/
theorem planeCell_natural (hR : ∀ r, (FundamentalGroupoid.map (R.map r)).Faithful)
    {a a' : (D.obj s).1 ⟶ (D.obj r).1} {g g' : (D.obj r).1 ⟶ M} {h h' : (D.obj s).1 ⟶ M}
    (w : a ≫ g = h) (w' : a' ≫ g' = h')
    (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a')
    (hp : IsTameClass (tamePlanes s r) p)
    (u : FundamentalGroupoid.mk (RoundModel.round hS g) ⟶ ⟨RoundModel.round hS g'⟩)
    (u' : FundamentalGroupoid.mk g ⟶ FundamentalGroupoid.mk g')
    (hu : RoundModel.roundClass hS g ≫ (FundamentalGroupoid.map (R.map r)).map u =
      u' ≫ RoundModel.roundClass hS g')
    (v : FundamentalGroupoid.mk (RoundModel.round hS h) ⟶ ⟨RoundModel.round hS h'⟩)
    (hv : RoundModel.roundClass hS h ≫ (FundamentalGroupoid.map (R.map s)).map v =
      compClass hC p u' w w' ≫ RoundModel.roundClass hS h')
    (x : F.obj (D.obj s)) :
    ((orbitLeg σ hQ s).map v).app x ≫ (T.planeCell hS hSelf a' w').hom.app x =
      (T.planeCell hS hSelf a w).hom.app x ≫
        ((orbitLeg σ hQ r).map u).app (((F.map (D.obj s) (D.obj r)).obj ⟨a⟩).obj x) ≫
          (planeLeg (σ := σ) (hQ := hQ) hS g').map (((F.map (D.obj s) (D.obj r)).map p).app x) := by
  let y := RoundModel.round hS g'
  let c := RoundModel.round (hSelf r) a'
  let pc := RoundModel.roundClass (hSelf r) a'
  obtain ⟨t, ht⟩ := exists_planeLift hS hSelf a' w'
  have hid : RoundModel.roundClass hS g' =
      RoundModel.roundClass hS g' ≫ (FundamentalGroupoid.map (R.map r)).map
        (𝟙 (FundamentalGroupoid.mk y)) :=
    ((congrArg (RoundModel.roundClass hS g' ≫ ·)
      ((FundamentalGroupoid.map (R.map r)).map_id _)).trans
      (Category.comp_id (RoundModel.roundClass hS g'))).symm
  have A' := T.planeCell_spec hS hSelf hR a' w' (𝟙 _) pc
    (RoundModel.isTameClass_roundClass (hSelf r) a') rfl t
    (ht.trans (congrArg (fun b => R.compose hC pc b w' rfl) hid)) x
  have hvt : RoundModel.roundClass hS h ≫ (FundamentalGroupoid.map (R.map s)).map (v ≫ t) =
      R.compose hC (p ≫ pc)
        (RoundModel.roundClass hS g ≫ (FundamentalGroupoid.map (R.map r)).map u) w rfl := by
    refine ((congrArg (_ ≫ ·) ((FundamentalGroupoid.map (R.map s)).map_comp v t)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hv).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ht))))).trans ?_
    exact ((compClass_comp hC p pc u' (RoundModel.roundClass hS g') w w'
      (R.map_pre c y).symm).symm.trans
        (congrArg (fun b => compClass hC (p ≫ pc) b w (R.map_pre c y).symm) hu.symm))
  have A := T.planeCell_spec hS hSelf hR a w u (p ≫ pc)
    (IsTameClass.comp (hSelf r).trans hp (RoundModel.isTameClass_roundClass (hSelf r) a')) rfl
    (v ≫ t) hvt x
  let Λ := (orbitLeg σ hQ r).obj ⟨y⟩
  let i : _ ≅ _ := Λ.mapIso (((F.map (D.obj s) (D.obj r)).mapIso (asIso pc)).app x) ≪≫
    (T.cell c y).app x
  exact natural_rearrange (congr_app ((orbitLeg σ hQ s).map_comp v t) x)
    (congr_app ((orbitLeg σ hQ r).map_id _) _)
    A' A ((congrArg Λ.map (congr_app ((F.map (D.obj s) (D.obj r)).map_comp p pc) x)).trans
      (Λ.map_comp _ _)) (inferInstanceAs (Mono i.hom))

end PlaneProducts.Transfer

end FactorizationHomology.Bridge

end
