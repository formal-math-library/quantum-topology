/-
A functor that fills models glued in layers, at the standard maps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.LayerModels
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ModelExtension

/-!
# Fillers of models glued in layers

Let models over `M` be glued in layers from an identification at the two standard maps, and let
all models be isotopic to one map so that the isotopies give one class at every overlap.  Then a
filler presents the identification as that class, conjugated by one agreement at the model, and
conversely such an agreement gives agreements at all the models which respect the gluing.

* `DiskFunctor.throughHom`: a class conjugated by agreements.
* `DiskFunctor.LayerModels.glue_app_iff`: the gluing and the standard identification.
* `DiskFunctor.LayerModels.exists_eq_throughHom`: the presentation.
-/

open CategoryTheory Topology

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe wι vE uE w vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}
  {E : Type uE} [Category.{vE} E] {M Z T : {X : C // P X}}

section Move

variable {Φ : F.obj Z ⥤ E}

theorem moveIso_symm {a a' : T.1 ⟶ Z.1} (p : Path.Homotopic.Quotient a a') :
    F.moveIso Φ p.symm = (F.moveIso Φ p).symm := by
  refine Iso.ext (NatTrans.ext (funext fun x => ?_))
  change Φ.map (((F.map T Z).map (Groupoid.inv
    (show (⟨a⟩ : FundamentalGroupoid (T.1 ⟶ Z.1)) ⟶ ⟨a'⟩ from p))).app x) = _
  rw [Groupoid.inv_eq_inv]
  rfl

theorem map_trans_app {a a' a'' : T.1 ⟶ Z.1} (p : Path.Homotopic.Quotient a a')
    (q : Path.Homotopic.Quotient a' a'') (x : F.obj T) :
    ((F.map T Z).map (X := ⟨a⟩) (Y := ⟨a''⟩) (p.trans q)).app x =
      ((F.map T Z).map (X := ⟨a⟩) (Y := ⟨a'⟩) p).app x ≫
        ((F.map T Z).map (X := ⟨a'⟩) (Y := ⟨a''⟩) q).app x :=
  NatTrans.congr_app ((F.map T Z).map_comp (X := ⟨a⟩) (Y := ⟨a'⟩) (Z := ⟨a''⟩) p q) x

end Move

variable {Φ : F.obj Z ⥤ E} {Ψ : F.obj M ⥤ E}

/-- A class between two composites, conjugated by agreements. -/
def throughHom {a b : T.1 ⟶ Z.1} {p q : Z.1 ⟶ M.1} (ξ : (F.map Z M).obj ⟨p⟩ ⋙ Ψ ≅ Φ)
    (ξ' : (F.map Z M).obj ⟨q⟩ ⋙ Ψ ≅ Φ) (ρ : Path.Homotopic.Quotient (a ≫ p) (b ≫ q))
    (y : F.obj T) :
    Φ.obj (((F.map T Z).obj ⟨a⟩).obj y) ⟶ Φ.obj (((F.map T Z).obj ⟨b⟩).obj y) :=
  ξ.inv.app _ ≫ Ψ.map ((F.mapComp a p _ rfl).inv.app y ≫
    ((F.map T M).map (X := ⟨a ≫ p⟩) (Y := ⟨b ≫ q⟩) ρ).app y ≫
      (F.mapComp b q _ rfl).hom.app y) ≫ ξ'.hom.app _

/-- **The comparison at an overlap, moved to other maps.** -/
theorem throughHom_move {a a' b b' : T.1 ⟶ Z.1} {p p' q q' : Z.1 ⟶ M.1}
    (ζ : (F.map Z M).obj ⟨p⟩ ⋙ Ψ ≅ Φ) (ζ' : (F.map Z M).obj ⟨q⟩ ⋙ Ψ ≅ Φ)
    (s : Path.Homotopic.Quotient a a') (t : Path.Homotopic.Quotient b b')
    (g : Path.Homotopic.Quotient p' p) (g' : Path.Homotopic.Quotient q' q)
    (w : a ≫ p = b ≫ q) (ρ : Path.Homotopic.Quotient (a' ≫ p') (b' ≫ q'))
    (hρ : ((classPrecomp hC a' g rfl rfl).trans (classPostcomp hC s.symm p rfl rfl)).trans
        (classPostcomp hC t q w.symm rfl) = ρ.trans (classPrecomp hC b' g' rfl rfl))
    (y : F.obj T) :
    (F.moveIso Φ s).inv.app y ≫ (ζ.inv.app _ ≫
        Ψ.map ((F.mapComp a p _ rfl).inv.app y ≫ (F.mapComp b q _ w.symm).hom.app y) ≫
          ζ'.hom.app _) ≫ (F.moveIso Φ t).hom.app y =
      throughHom (F.moveIso Ψ g ≪≫ ζ) (F.moveIso Ψ g' ≪≫ ζ') ρ y := by
  have hρ' := congrArg (fun m => ((F.map T M).map (X := ⟨a' ≫ p'⟩) (Y := ⟨b' ≫ q⟩) m).app y) hρ
  rw [← Iso.symm_hom, ← moveIso_symm]
  generalize hs : s.symm = s' at hρ hρ'
  induction s' using Path.Homotopic.Quotient.ind with | mk γs =>
  induction t using Path.Homotopic.Quotient.ind with | mk γt =>
  induction g using Path.Homotopic.Quotient.ind with | mk γg =>
  induction g' using Path.Homotopic.Quotient.ind with | mk γg' =>
  have h₁ := F.mapComp_left γs p rfl rfl y
  have h₂ := F.mapComp_left γt q w.symm rfl y
  have h₃ := F.mapComp_right a' γg rfl rfl y
  have h₄ := F.mapComp_right b' γg' rfl rfl y
  exact chain Φ Ψ ((F.map Z M).obj ⟨p⟩) ((F.map Z M).obj ⟨q⟩) ζ ζ'
    ((F.mapComp a p _ rfl).app y) ((F.mapComp b q _ w.symm).app y)
    ((F.mapComp a' p _ rfl).app y) ((F.mapComp b' q _ rfl).app y)
    ((F.mapComp a' p' _ rfl).app y) ((F.mapComp b' q' _ rfl).app y)
    (((F.map T M).mapIso (asIso (show (⟨a' ≫ p'⟩ : FundamentalGroupoid (T.1 ⟶ M.1)) ⟶ ⟨a' ≫ p⟩
      from classPrecomp hC a' (Path.Homotopic.Quotient.mk γg) rfl rfl))).app y)
    (((F.map Z M).mapIso (asIso (show (⟨p'⟩ : FundamentalGroupoid (Z.1 ⟶ M.1)) ⟶ ⟨p⟩
      from Path.Homotopic.Quotient.mk γg))).app _)
    h₁ h₂ h₃ h₄
    (by simp only [map_trans_app, Category.assoc] at hρ'; exact hρ')
where
  /-- The equation. -/
  chain {U V : Type (w + 1)} [Category.{w} U] [Category.{w} V] (L : U ⥤ E) (R : V ⥤ E)
      (I J : U ⥤ V) (ζ : I ⋙ R ≅ L) (ζ' : J ⋙ R ≅ L) {xa xa' xb xb' : U} {m m' n m₀ n₀ : V}
      {I' J' : U ⥤ V}
      (c : m ≅ I.obj xa) (d : m ≅ J.obj xb) (c₁ : m' ≅ I.obj xa') (d₁ : n ≅ J.obj xb')
      (c₀ : m₀ ≅ I'.obj xa') (d₀ : n₀ ≅ J'.obj xb') (pg : m₀ ≅ m') (G : I'.obj xa' ≅ I.obj xa')
      {us : xa' ⟶ xa} {ut : xb ⟶ xb'} {ps : m' ⟶ m} {pt : m ⟶ n} {pg' : n₀ ⟶ n}
      {G' : J'.obj xb' ⟶ J.obj xb'} {r : m₀ ⟶ n₀}
      (h₁ : ps ≫ c.hom = c₁.hom ≫ I.map us) (h₂ : pt ≫ d₁.hom = d.hom ≫ J.map ut)
      (h₃ : pg.hom ≫ c₁.hom = c₀.hom ≫ G.hom) (h₄ : pg' ≫ d₁.hom = d₀.hom ≫ G')
      (hr : pg.hom ≫ ps ≫ pt = r ≫ pg') :
      L.map us ≫ (ζ.inv.app xa ≫ R.map (c.inv ≫ d.hom) ≫ ζ'.hom.app xb) ≫ L.map ut =
        (ζ.inv.app xa' ≫ R.map G.inv) ≫ R.map (c₀.inv ≫ r ≫ d₀.hom) ≫
          R.map G' ≫ ζ'.hom.app xb' := by
    have n₁ := ζ.inv.naturality us
    have n₂ := ζ'.hom.naturality ut
    simp only [Functor.comp_map, Functor.comp_obj] at n₁ n₂
    have e : I.map us ≫ c.inv ≫ d.hom ≫ J.map ut =
        G.inv ≫ c₀.inv ≫ r ≫ d₀.hom ≫ G' := by
      have e₁ : I.map us ≫ c.inv = c₁.inv ≫ ps := by
        rw [Iso.eq_inv_comp, ← reassoc_of% h₁, Iso.hom_inv_id, Category.comp_id]
      have e₂ : G.inv ≫ c₀.inv = c₁.inv ≫ pg.inv := by
        rw [← cancel_mono pg.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          ← cancel_mono c₁.hom, Category.assoc, Category.assoc, h₃]
        simp
      rw [reassoc_of% e₁, reassoc_of% e₂, ← h₂, ← h₄, ← reassoc_of% hr, Iso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, ← n₂, reassoc_of% n₁, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, Category.assoc, Category.assoc, e]
    simp only [Functor.map_comp, Category.assoc]

namespace LayerModels

variable {P₀ : C → Prop} {N : {X : C // P X}} {S : ThreeLayers Z T N} {ι : Type wι}
  [LinearOrder ι] (L : LayerModels hC P₀ M.1 S ι)
  (θ : (F.map T Z).obj ⟨S.left⟩ ⋙ Φ ≅ (F.map T Z).obj ⟨S.right⟩ ⋙ Φ) {μ : Z.1 ⟶ M.1}
  (γ : ∀ i, Path.Homotopic.Quotient μ (L.incl i))
  {ρ : Path.Homotopic.Quotient (S.left ≫ μ) (S.right ≫ μ)}
  (hρ : ∀ i j h, ((classPrecomp hC S.left (γ i) rfl rfl).trans
      (classPostcomp hC (L.fstPath i j h).symm (L.incl i) rfl rfl)).trans
      (classPostcomp hC (L.sndPath i j h) (L.incl j) (L.square i j h).symm rfl) =
    ρ.trans (classPrecomp hC S.right (γ j) rfl rfl))

include hρ in
/-- **The gluing is the comparison of agreements exactly where the standard identification is the
conjugated class.** -/
theorem glue_app_iff {i j : ι} (h : i < j) (ζ : (F.map Z M).obj ⟨L.incl i⟩ ⋙ Ψ ≅ Φ)
    (ζ' : (F.map Z M).obj ⟨L.incl j⟩ ⋙ Ψ ≅ Φ) (y : F.obj T) :
    (L.glue θ i j h).hom.app y = ζ.inv.app _ ≫
        Ψ.map ((F.mapComp (L.fst i j h) (L.incl i) _ rfl).inv.app y ≫
          (F.mapComp (L.snd i j h) (L.incl j) _ (L.square i j h).symm).hom.app y) ≫
          ζ'.hom.app _ ↔
      θ.hom.app y = throughHom (F.moveIso Ψ (γ i) ≪≫ ζ) (F.moveIso Ψ (γ j) ≪≫ ζ') ρ y := by
  rw [← throughHom_move ζ ζ' (L.fstPath i j h) (L.sndPath i j h) (γ i) (γ j) (L.square i j h) ρ
    (hρ i j h) y, glue, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    Iso.symm_hom]
  constructor <;> intro e
  · rw [← e]
    simp
  · rw [e]
    simp

include hρ in
/-- **A filler presents the standard identification as the conjugated class.** -/
theorem exists_eq_throughHom {i₀ i₁ i₂ : ι} (h : i₀ < i₁) (h' : i₁ < i₂)
    (ζ : ∀ i, (F.map Z M).obj ⟨L.incl i⟩ ⋙ Ψ ≅ Φ)
    (hglue : ∀ i j h y, (L.glue θ i j h).hom.app y = (ζ i).inv.app _ ≫
      Ψ.map ((F.mapComp (L.fst i j h) (L.incl i) _ rfl).inv.app y ≫
        (F.mapComp (L.snd i j h) (L.incl j) _ (L.square i j h).symm).hom.app y) ≫
        (ζ j).hom.app _)
    (hleft : ∀ x : F.obj Z, ∃ y, Nonempty (x ≅ ((F.map T Z).obj ⟨S.left⟩).obj y)) :
    ∃ ξ : (F.map Z M).obj ⟨μ⟩ ⋙ Ψ ≅ Φ, ∀ y, θ.hom.app y = throughHom ξ ξ ρ y := by
  let ξ := fun i => F.moveIso Ψ (γ i) ≪≫ ζ i
  have e : ∀ i j (h : i < j) y, θ.hom.app y = throughHom (ξ i) (ξ j) ρ y := fun i j h y =>
    (L.glue_app_iff θ γ hρ h (ζ i) (ζ j) y).1 (hglue i j h y)
  have hL : ∀ y, (ξ i₀).inv.app (((F.map T Z).obj ⟨S.left⟩).obj y) = (ξ i₁).inv.app _ := by
    intro y
    have he := (e i₀ i₂ (h.trans h') y).symm.trans (e i₁ i₂ h' y)
    simp only [throughHom] at he
    exact (cancel_mono _).1 he
  have hξ : ξ i₀ = ξ i₁ := by
    refine Iso.symm_eq_iff.1 (Iso.ext (NatTrans.ext (funext fun x => ?_)))
    obtain ⟨y, ⟨a⟩⟩ := hleft x
    rw [← cancel_mono (((F.map Z M).obj ⟨μ⟩ ⋙ Ψ).map a.hom)]
    simp only [Iso.symm_hom]
    rw [← (ξ i₀).inv.naturality, ← (ξ i₁).inv.naturality, hL y]
  exact ⟨ξ i₀, fun y => by rw [e i₀ i₁ h y, hξ]⟩

include hρ in
/-- **An agreement which presents the standard identification respects the gluing.** -/
theorem glue_app_of_eq_throughHom (ξ : (F.map Z M).obj ⟨μ⟩ ⋙ Ψ ≅ Φ)
    (hξ : ∀ y, θ.hom.app y = throughHom ξ ξ ρ y) {i j : ι} (h : i < j) (y : F.obj T) :
    (L.glue θ i j h).hom.app y = ((F.moveIso Ψ (γ i)).symm ≪≫ ξ).inv.app _ ≫
      Ψ.map ((F.mapComp (L.fst i j h) (L.incl i) _ rfl).inv.app y ≫
        (F.mapComp (L.snd i j h) (L.incl j) _ (L.square i j h).symm).hom.app y) ≫
        ((F.moveIso Ψ (γ j)).symm ≪≫ ξ).hom.app _ :=
  (L.glue_app_iff θ γ hρ h _ _ y).2 (by
    rw [Iso.self_symm_id_assoc, Iso.self_symm_id_assoc]
    exact hξ y)

end LayerModels

/-- An object is in the image of a map which has a section up to isotopy. -/
theorem exists_iso_of_section {l : T.1 ⟶ Z.1} {e : Z.1 ⟶ T.1}
    (p : Nonempty (Path (e ≫ l) (𝟙 Z.1))) (x : F.obj Z) :
    ∃ y, Nonempty (x ≅ ((F.map T Z).obj ⟨l⟩).obj y) :=
  p.elim fun γ => ⟨((F.map Z T).obj ⟨e⟩).obj x, ⟨((F.mapId Z).app x).symm ≪≫
    (((F.map Z Z).mapIso (asIso (show (⟨e ≫ l⟩ : FundamentalGroupoid (Z.1 ⟶ Z.1)) ⟶ ⟨𝟙 Z.1⟩
      from Path.Homotopic.Quotient.mk γ))).app x).symm ≪≫ (F.mapComp e l _ rfl).app x⟩⟩

end FactorizationHomology.Bridge.DiskFunctor

end
