import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CoverPullback
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaDiagram
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaRestriction
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Globular

/-!
# Covers in the data of squares of a Segal diagram over Segal's category

In the data of squares of the homotopy categories of the rows of a Segal diagram, arrows between
the faces of two chains agreeing on the common face of a cover come from an arrow, arrows with
invertible faces are invertible, the Eckmann–Hilton principle holds, and in the ground diagram
two chains joined by any arrow on the common face come from one chain.

## Main definitions and results

* `HigherCat.GammaFibred.chains`
* `HigherCat.GammaFibred.exists_lift_chains`, `HigherCat.GammaFibred.isIso_of_cover_chains`,
  `HigherCat.GammaFibred.isIso_of_globular_chains`
* `HigherCat.GammaFibred.exists_glue_chains`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

namespace Fam

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P) {n : K}

/-- The family of one object. -/
abbrev single (z : P.obj (((1 : ℕ) : SegalGamma), n)) : Fam P n :=
  ⟨1, fun _ => z⟩

/-- The total of the family of one object is isomorphic to it. -/
theorem nonempty_total_single_iso (z : P.obj (((1 : ℕ) : SegalGamma), n)) :
    Nonempty ((single z).total hP ≅ z) := by
  have e : (SegalGamma.segalMorphism 1 0) = SegalGamma.foldMorphism 1 :=
    SegalGamma.hom_ext (by decide)
  obtain ⟨g, hg, hg'⟩ := exists_factor (isCocart_toTotal hP (single z)) ((single z).proj hP 0)
    (𝟙 _) (((single z).proj_base hP 0).trans ((congrArg (hom₂ · (𝟙 n)) e).trans
      (Category.comp_id _).symm))
  obtain ⟨v, rfl⟩ := exists_vert_eq g hg
  have : IsIso v := (isCocart_vert_iff v).1
    ((isCocart_toTotal hP _).of_comp (by rw [hg']; exact isCocart_proj hP _ 0))
  exact ⟨asIso v⟩

/-- An arrow of restrictions, between the images of the totals. -/
noncomputable def conj {m : K} (θ : n ⟶ m) {X Y : Fam P n}
    (f : (X.res θ).total hP ⟶ (Y.res θ).total hP) :
    (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj (X.total hP) ⟶
      (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj (Y.total hP) :=
  resIso hP θ X ≫ f ≫ inv (resIso hP θ Y)

/-- An arrow between totals whose image is the conjugate of an arrow restricts to that arrow. -/
theorem resHom_of_map_eq {m : K} (θ : n ⟶ m) {X Y : Fam P n} {w : X.total hP ⟶ Y.total hP}
    {f : (X.res θ).total hP ⟶ (Y.res θ).total hP}
    (h : (P.map (hom₂ (𝟙 _) θ)).toFunctor.map w = conj hP θ f) : resHom hP θ w = f := by
  rw [resHom_eq, h, conj]
  simp

/-- Arrows out of restrictions of a family, made from arrows out of the images of an object that
agree on a common image, agree there. -/
theorem comp_resHom_eq {a b c : K} {θ : n ⟶ a} {φ : n ⟶ b} {γ : a ⟶ c} {δ : b ⟶ c}
    (hχ : θ ≫ γ = φ ≫ δ) {Z : Fam P n} {z : P.obj (((1 : ℕ) : SegalGamma), n)}
    (σ : Z.total hP ⟶ z) {x : Fam P a} {y : Fam P b}
    {f : (x.res γ).total hP ⟶ (y.res δ).total hP}
    (i : (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z ⟶ x.total hP)
    (j : (P.map (hom₂ (𝟙 _) φ)).toFunctor.obj z ⟶ y.total hP)
    (k : (P.map (hom₂ (𝟙 _) γ)).toFunctor.obj ((P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z) =
      (P.map (hom₂ (𝟙 _) δ)).toFunctor.obj ((P.map (hom₂ (𝟙 _) φ)).toFunctor.obj z))
    (hij : (P.map (hom₂ (𝟙 _) γ)).toFunctor.map i ≫ resIso hP γ x ≫ f ≫ inv (resIso hP δ y) =
      eqToHom k ≫ (P.map (hom₂ (𝟙 _) δ)).toFunctor.map j) :
    (⟨_, _, resHom hP γ (inv (resIso hP θ Z) ≫ (P.map (hom₂ (𝟙 _) θ)).toFunctor.map σ ≫ i) ≫
        f⟩ : Mor hP c) =
      ⟨_, _, resHom hP δ (inv (resIso hP φ Z) ≫ (P.map (hom₂ (𝟙 _) φ)).toFunctor.map σ ≫ j)⟩ := by
  have hij' : (P.map (hom₂ (𝟙 _) γ)).toFunctor.map i ≫ resIso hP γ x ≫ f =
      eqToHom k ≫ (P.map (hom₂ (𝟙 _) δ)).toFunctor.map j ≫ resIso hP δ y := by
    simpa using congrArg (· ≫ resIso hP δ y) hij
  rw [resHom_conj, resHom_conj]
  simp only [Category.assoc, hij']
  have key : ∀ {χ χ' : n ⟶ c} (_ : χ = χ') {Z₁ Z₂ : Fam P c}
      (e₁ : Z₁ = Z.res χ) (e₂ : Z₂ = Z.res χ') {W : Fam P c} {t₁ t₂}
      (h₁ : (P.map (hom₂ (𝟙 _) χ)).toFunctor.obj z = t₁)
      (h₁₂ : t₁ = t₂) (h₂ : (P.map (hom₂ (𝟙 _) χ')).toFunctor.obj z = t₂)
      (rest : t₂ ⟶ W.total hP),
      (⟨Z₁, W, eqToHom (congrArg (total hP) e₁) ≫ inv (resIso hP χ Z) ≫
          (P.map (hom₂ (𝟙 _) χ)).toFunctor.map σ ≫ eqToHom h₁ ≫ eqToHom h₁₂ ≫ rest⟩ : Mor hP c) =
      ⟨Z₂, W, eqToHom (congrArg (total hP) e₂) ≫ inv (resIso hP χ' Z) ≫
          (P.map (hom₂ (𝟙 _) χ')).toFunctor.map σ ≫ eqToHom h₂ ≫ rest⟩ := by
    intro χ χ' hχ Z₁ Z₂ e₁ e₂ W t₁ t₂ h₁ h₁₂ h₂ rest
    subst hχ e₁ e₂ h₁ h₁₂
    simp
  exact key hχ (res_res θ γ Z) (res_res φ δ Z) (map_map_total θ γ z).symm k
    (map_map_total φ δ z).symm _

end Fam

section Chains

open PointedMorita

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} (hA : IsSegalDiagram A)
  {a b c n : ℕ}

/-- The data of squares of a Segal diagram. -/
noncomputable abbrev chains : SquareData.{u} :=
  squareData (hasSegalEquivalences_hoFunctor hA)

/-- Equal arrows of chains along equal maps give equal conjugates. -/
theorem arrow_conj_eq {m l : SimplexCategoryᵒᵖ} {θ θ' : m ⟶ l} (h : θ = θ')
    {X Y : Fam (hoFunctor hA) m}
    {f : (X.res θ).total (hasSegalEquivalences_hoFunctor hA) ⟶
      (Y.res θ).total (hasSegalEquivalences_hoFunctor hA)}
    {f' : (X.res θ').total (hasSegalEquivalences_hoFunctor hA) ⟶
      (Y.res θ').total (hasSegalEquivalences_hoFunctor hA)}
    (e : (⟨_, _, f⟩ : Mor (hasSegalEquivalences_hoFunctor hA) l) = ⟨_, _, f'⟩) :
    HoPoint.arrow (hZ := hA.row _ l) (Fam.conj (hasSegalEquivalences_hoFunctor hA) θ f) =
      HoPoint.arrow (hZ := hA.row _ l)
        (Fam.conj (hasSegalEquivalences_hoFunctor hA) θ' f') := by
  subst h
  obtain rfl : f = f' := eq_of_heq (Mor.mk.inj e).2.2
  rfl

/-- Arrows between the faces of two chains which agree on the common face of a cover are the
faces of an arrow. -/
theorem exists_lift_chains {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌}
    (hc : IsCover θ φ γ δ) (x y : (chains hA).Ob n) (f : (chains hA).Mor a)
    (g : (chains hA).Mor b) (hfs : (chains hA).src f = (chains hA).res θ x)
    (hft : (chains hA).tgt f = (chains hA).res θ y) (hgs : (chains hA).src g = (chains hA).res φ x)
    (hgt : (chains hA).tgt g = (chains hA).res φ y)
    (e : (chains hA).resM γ f = (chains hA).resM δ g) :
    ∃ w : (chains hA).Mor n, (chains hA).src w = x ∧ (chains hA).tgt w = y ∧
      (chains hA).resM θ w = f ∧ (chains hA).resM φ w = g := by
  let hP := hasSegalEquivalences_hoFunctor hA
  obtain ⟨_, _, f⟩ := f
  obtain rfl := hfs
  obtain rfl := hft
  obtain ⟨_, _, g⟩ := g
  obtain rfl := hgs
  obtain rfl := hgt
  let α := Fam.conj hP θ.op f
  let β := Fam.conj hP φ.op g
  have key : ((HoPoint.arrow (hZ := hA.row _ (op ⦋a⦌)) α).map (resMap A γ.op)) =
      (HoPoint.arrow (hZ := hA.row _ (op ⦋b⦌)) β).map (resMap A δ.op) := by
    have h₁ := congrArg (HoPoint.arrow (hZ := hA.row _ (op ⦋c⦌))) (Fam.map_conj hP θ.op γ.op f)
    have h₂ := congrArg (HoPoint.arrow (hZ := hA.row _ (op ⦋c⦌))) (Fam.map_conj hP φ.op δ.op g)
    refine (h₁.trans (HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _)).trans
      (Eq.trans ?_ (h₂.trans (HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _)).symm)
    refine arrow_conj_eq hA (by rw [← op_comp, ← op_comp, hc.comp_eq]) ?_
    have mk_eq : ∀ {X X' Y Y' : Fam (hoFunctor hA) (op ⦋c⦌)} (hX : X' = X) (hY : Y = Y')
        (v : X.total hP ⟶ Y.total hP),
        (⟨X', Y', eqToHom (congrArg (Fam.total hP) hX) ≫ v ≫
          eqToHom (congrArg (Fam.total hP) hY)⟩ : Mor hP (op ⦋c⦌)) = ⟨X, Y, v⟩ := by
      intro X X' Y Y' hX hY v
      subst hX hY
      simp
    exact (mk_eq (Fam.res_res θ.op γ.op x).symm (Fam.res_res θ.op γ.op y) _).trans
      (Eq.trans e (mk_eq (Fam.res_res φ.op δ.op x).symm (Fam.res_res φ.op δ.op y) _).symm)
  obtain ⟨w, hws, hwt, hw₁, hw₂⟩ := HoArrow.exists_lift_of_cover
    (fun l => (hA.row _ (op ⦋n⦌)).1 l.unop.len) (fun l => (hA.row _ (op ⦋a⦌)).1 l.unop.len)
    (fun l => (hA.row _ (op ⦋b⦌)).1 l.unop.len) (fun l => (hA.row _ (op ⦋c⦌)).1 l.unop.len)
    (isHomotopyPullback_resMap hA hc) (x.total hP).point (y.total hP).point
    (HoPoint.arrow α) (HoPoint.arrow β) rfl rfl rfl rfl key
  obtain ⟨w, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hA.row _ (op ⦋n⦌)) w (p := x.total hP)
    (q := y.total hP) hws hwt
  have eα : ((hoFunctor hA).map (hom₂ (𝟙 _) θ.op)).toFunctor.map w = α :=
    HoPoint.arrow_injective hw₁
  have eβ : ((hoFunctor hA).map (hom₂ (𝟙 _) φ.op)).toFunctor.map w = β :=
    HoPoint.arrow_injective hw₂
  exact ⟨⟨x, y, w⟩, rfl, rfl, congrArg (Mor.mk _ _) (Fam.resHom_of_map_eq hP θ.op eα),
    congrArg (Mor.mk _ _) (Fam.resHom_of_map_eq hP φ.op eβ)⟩

/-- An arrow with invertible faces is invertible. -/
theorem isIso_of_cover_chains {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌}
    (hc : IsCover θ φ γ δ) (w : (chains hA).Mor n)
    (h₁ : (chains hA).IsIso ((chains hA).resM θ w))
    (h₂ : (chains hA).IsIso ((chains hA).resM φ w)) : (chains hA).IsIso w := by
  let hP := hasSegalEquivalences_hoFunctor hA
  obtain ⟨x, y, w⟩ := w
  have h₁' : IsIso (Fam.resHom hP θ.op w) := (isIso_squareData_iff hP _).1 h₁
  have h₂' : IsIso (Fam.resHom hP φ.op w) := (isIso_squareData_iff hP _).1 h₂
  rw [Fam.resHom_eq, isIso_comp_left_iff, isIso_comp_right_iff] at h₁' h₂'
  exact (isIso_squareData_iff hP _).2 (HoPoint.isIso_of_cover (hA.row _ (op ⦋n⦌))
    (hA.row _ (op ⦋a⦌)) (hA.row _ (op ⦋b⦌)) (hA.row _ (op ⦋c⦌))
    (isHomotopyPullback_resMap hA hc) w h₁' h₂')

/-- Conjugation by an identification keeps and reflects invertibility, also of composites. -/
theorem isIso_eqToHom_conj {C : Type*} [Category C] {p q : C} (h : p = q) (v w : p ⟶ p) :
    (IsIso (v ≫ w) →
      IsIso ((eqToHom h.symm ≫ v ≫ eqToHom h) ≫ eqToHom h.symm ≫ w ≫ eqToHom h)) ∧
    (IsIso (eqToHom h.symm ≫ v ≫ eqToHom h) → IsIso v) := by
  subst h
  simp

/-- The principle for endomorphisms of the total of a degenerate edge. -/
theorem isIso_of_globular_total (x : Fam (hoFunctor hA) (op ⦋0⦌))
    (f g : (x.res (vtx (m := 1) (n := 0) ![0, 0]).op).total (hasSegalEquivalences_hoFunctor hA) ⟶
      (x.res (vtx (m := 1) (n := 0) ![0, 0]).op).total (hasSegalEquivalences_hoFunctor hA))
    (hf : Fam.resHom (hasSegalEquivalences_hoFunctor hA) (vtx (m := 0) (n := 1) ![0]).op f = 𝟙 _)
    (hf₁ : IsIso
      (Fam.resHom (hasSegalEquivalences_hoFunctor hA) (vtx (m := 0) (n := 1) ![1]).op f))
    [IsIso (f ≫ g)] : IsIso f := by
  let hP := hasSegalEquivalences_hoFunctor hA
  let Y := A.obj ((1 : ℕ) : SegalGamma)
  have hS : ∀ m : ℕ, IsSegalSpace (Y _⦋m⦌) := fun m => hA.row _ (op ⦋m⦌)
  have hG : HasGluedTriangles Y := fun l => IsSegalSpace.isHomotopyPullback_δ (hA.column l)
  let s : op ⦋0⦌ ⟶ op ⦋1⦌ := (vtx ![0, 0]).op
  let d₀ : op ⦋1⦌ ⟶ op ⦋0⦌ := (vtx ![0]).op
  let d₁ : op ⦋1⦌ ⟶ op ⦋0⦌ := (vtx ![1]).op
  have hs : resMap A s = Y.σ (0 : Fin 1) := by
    rw [resMap_eq]
    exact congrArg (fun t : ⦋1⦌ ⟶ ⦋0⦌ => Y.map t.op) (Subsingleton.elim _ _)
  have hδ₁ : resMap A d₀ = Y.δ (1 : Fin 2) := by
    rw [resMap_eq]
    exact congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => Y.map t.op) (by decide)
  have hδ₀ : resMap A d₁ = Y.δ (0 : Fin 2) := by
    rw [resMap_eq]
    exact congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => Y.map t.op) (by decide)
  let p : HoPoint (hS 0) := x.total hP
  have hp : ((hoFunctor hA).map (hom₂ (𝟙 _) s)).toFunctor.obj (x.total hP) =
      (HoPoint.map (hZ' := hS 1) (Y.σ (0 : Fin 1))).obj p := by
    rw [← hs]
    rfl
  let F₀ := ((hoFunctor hA).map (hom₂ (k := 1) (l := 1) (𝟙 _) d₀)).toFunctor
  let F₁ := ((hoFunctor hA).map (hom₂ (k := 1) (l := 1) (𝟙 _) d₁)).toFunctor
  have hFf : F₀.map f = 𝟙 _ := by
    rw [Fam.resHom_eq, IsIso.inv_comp_eq, Category.comp_id, ← IsIso.eq_comp_inv,
      IsIso.hom_inv_id] at hf
    exact hf
  have hFf₁ : IsIso (F₁.map f) := by
    rw [Fam.resHom_eq, isIso_comp_left_iff, isIso_comp_right_iff] at hf₁
    exact hf₁
  let ρ := asIso (Fam.resIso hP s x)
  let f₀ := ρ.hom ≫ f ≫ ρ.inv
  let g₀ := ρ.hom ≫ g ≫ ρ.inv
  let f' : (HoPoint.map (hZ' := hS 1) (Y.σ (0 : Fin 1))).obj p ⟶
      (HoPoint.map (Y.σ (0 : Fin 1))).obj p := eqToHom hp.symm ≫ f₀ ≫ eqToHom hp
  let g' : (HoPoint.map (hZ' := hS 1) (Y.σ (0 : Fin 1))).obj p ⟶
      (HoPoint.map (Y.σ (0 : Fin 1))).obj p := eqToHom hp.symm ≫ g₀ ≫ eqToHom hp
  have hfg : IsIso (f₀ ≫ g₀) := by
    have e : f₀ ≫ g₀ = ρ.hom ≫ (f ≫ g) ≫ ρ.inv := by simp [f₀, g₀]
    rw [e]
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance inferInstance)
  have : IsIso (f' ≫ g') := (isIso_eqToHom_conj hp f₀ g₀).1 hfg
  have ef : HoPoint.arrow (hZ := hS 1) f' = HoPoint.arrow (hZ := hS 1) f₀ :=
    HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _
  -- the two hypotheses of the principle
  have e₁ : (HoPoint.arrow (hZ := hS 1) f').map (Y.δ (1 : Fin 2)) = HoArrow.id p.point := by
    rw [ef, ← hδ₁]
    change HoPoint.arrow (F₀.map f₀) = _
    rw [Functor.map_comp, Functor.map_comp, hFf, Category.id_comp, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    refine (HoPoint.arrow_id _).trans (congrArg HoArrow.id ?_)
    change ((resMap A d₀).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((resMap A s).app (op ⦋0⦌)).app (op ⦋0⦌) p.point) = p.point
    rw [hδ₁, hs]
    exact congrArg (fun k => (k.app (op ⦋0⦌)).app (op ⦋0⦌) p.point)
      (Y.δ_comp_σ_succ' (i := (0 : Fin 1)) (j := (1 : Fin 2)) rfl)
  have e₂ : IsIso ((HoPoint.map (hZ := hS 1) (hZ' := hS 0) (Y.δ (0 : Fin 2))).map f') := by
    have : IsIso (F₁.map f₀) := by
      rw [Functor.map_comp, Functor.map_comp]
      infer_instance
    rw [HoPoint.isIso_iff, HoPoint.arrow_map, ef, ← hδ₀]
    exact (HoPoint.isIso_iff _).1 this
  have : IsIso f' := HoPoint.isIso_of_globular hS hG p f' g' e₁ e₂
  have : IsIso f₀ := (isIso_eqToHom_conj hp f₀ g₀).2 this
  have e : f = ρ.inv ≫ f₀ ≫ ρ.hom := by simp [f₀]
  rw [e]
  infer_instance

/-- Endomorphisms of a degenerate edge with identity first sides and the second side of the first
invertible: the first is invertible when the composite is. -/
theorem isIso_of_globular_chains (x : (chains hA).Ob 0) (f g : (chains hA).Mor 1)
    (h : (chains hA).tgt f = (chains hA).src g)
    (hfs : (chains hA).src f = (chains hA).res (vtx ![0, 0]) x)
    (hft : (chains hA).tgt f = (chains hA).res (vtx ![0, 0]) x)
    (hgt : (chains hA).tgt g = (chains hA).res (vtx ![0, 0]) x)
    (hf : (chains hA).resM (vtx ![0]) f = (chains hA).one x)
    (hf₁ : (chains hA).IsIso ((chains hA).resM (vtx ![1]) f))
    (hfg : (chains hA).IsIso ((chains hA).comp f g h)) : (chains hA).IsIso f := by
  let hP := hasSegalEquivalences_hoFunctor hA
  obtain ⟨X₁, X₂, f⟩ := f
  obtain rfl : X₁ = Fam.res (vtx (m := 1) (n := 0) ![0, 0]).op x := hfs
  obtain rfl : X₂ = Fam.res (vtx (m := 1) (n := 0) ![0, 0]).op x := hft
  obtain ⟨Z₁, Z₂, g⟩ := g
  obtain rfl : Fam.res (vtx (m := 1) (n := 0) ![0, 0]).op x = Z₁ := h
  obtain rfl : Z₂ = Fam.res (vtx (m := 1) (n := 0) ![0, 0]).op x := hgt
  have hfg' := (isIso_squareData_iff hP _).1 hfg
  have : ∀ (M : Mor hP (op ⦋0⦌)), M = Mor.one x → ∀ h : M.src = M.tgt,
      M.hom = eqToHom (congrArg (Fam.total hP) h) := by
    intro M e h
    subst e
    rfl
  have e : IsIso (f ≫ g) := by
    change IsIso (f ≫ 𝟙 ((Fam.res (vtx (m := 1) (n := 0) ![0, 0]).op x).total hP) ≫ g) at hfg'
    rwa [Category.id_comp] at hfg'
  have := isIso_of_globular_total hA x f g ((this _ hf rfl).trans (eqToHom_refl _ rfl))
    ((isIso_squareData_iff hP _).1 hf₁)
  exact (isIso_squareData_iff hP _).2 this

/-- The gluing in the ground diagram, for the totals. -/
theorem exists_glue_total {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌}
    (hc : IsCover θ φ γ δ) (x : Fam (hoFunctor (isSegalDiagram_ground hA)) (op ⦋a⦌))
    (y : Fam (hoFunctor (isSegalDiagram_ground hA)) (op ⦋b⦌))
    (f : (x.res γ.op).total (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) ⟶
      (y.res δ.op).total (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))) :
    ∃ (z : Fam (hoFunctor (isSegalDiagram_ground hA)) (op ⦋n⦌))
      (i : (z.res θ.op).total (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) ⟶
        x.total (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)))
      (j : (z.res φ.op).total (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) ⟶
        y.total (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))),
      (⟨_, _, Fam.resHom _ γ.op i ≫ f⟩ :
          Mor (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (op ⦋c⦌)) =
        ⟨_, _, Fam.resHom _ δ.op j⟩ := by
  let hA₀ := isSegalDiagram_ground hA
  let hP := hasSegalEquivalences_hoFunctor hA₀
  let e := Fam.resIso hP γ.op x ≫ f ≫ inv (Fam.resIso hP δ.op y)
  obtain ⟨z, i, j, k, -, -, hij⟩ := HoPoint.exists_glue_of_cover (hA₀.row _ (op ⦋n⦌))
    (hA₀.row _ (op ⦋a⦌)) (hA₀.row _ (op ⦋b⦌)) (hA₀.row _ (op ⦋c⦌))
    (isHomotopyPullback_resMap hA₀ hc) (x.total hP) (y.total hP) e
    (isPath_hoFunctor_ground hA e)
  obtain ⟨σ⟩ := Fam.nonempty_total_single_iso hP (P := hoFunctor hA₀) z
  refine ⟨Fam.single z, inv (Fam.resIso hP θ.op (Fam.single z)) ≫
      ((hoFunctor hA₀).map (hom₂ (𝟙 _) θ.op)).toFunctor.map σ.hom ≫ i,
    inv (Fam.resIso hP φ.op (Fam.single z)) ≫
      ((hoFunctor hA₀).map (hom₂ (𝟙 _) φ.op)).toFunctor.map σ.hom ≫ j, ?_⟩
  exact Fam.comp_resHom_eq hP (congrArg Quiver.Hom.op hc.comp_eq) σ.hom i j k hij

/-- In the ground diagram two chains joined by an arrow on the common face of a cover come from
one chain. -/
theorem exists_glue_chains {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌}
    (hc : IsCover θ φ γ δ) (x : (chains (isSegalDiagram_ground hA)).Ob a)
    (y : (chains (isSegalDiagram_ground hA)).Ob b)
    (f : (chains (isSegalDiagram_ground hA)).Mor c)
    (hfs : (chains (isSegalDiagram_ground hA)).src f =
      (chains (isSegalDiagram_ground hA)).res γ x)
    (hft : (chains (isSegalDiagram_ground hA)).tgt f =
      (chains (isSegalDiagram_ground hA)).res δ y) :
    ∃ (z : (chains (isSegalDiagram_ground hA)).Ob n)
      (i : (chains (isSegalDiagram_ground hA)).Mor a)
      (j : (chains (isSegalDiagram_ground hA)).Mor b),
      (chains (isSegalDiagram_ground hA)).src i = (chains (isSegalDiagram_ground hA)).res θ z ∧
      (chains (isSegalDiagram_ground hA)).tgt i = x ∧
      (chains (isSegalDiagram_ground hA)).src j = (chains (isSegalDiagram_ground hA)).res φ z ∧
      (chains (isSegalDiagram_ground hA)).tgt j = y ∧
        ∃ h : (chains (isSegalDiagram_ground hA)).tgt
            ((chains (isSegalDiagram_ground hA)).resM γ i) =
              (chains (isSegalDiagram_ground hA)).src f,
          (chains (isSegalDiagram_ground hA)).comp
              ((chains (isSegalDiagram_ground hA)).resM γ i) f h =
            (chains (isSegalDiagram_ground hA)).resM δ j := by
  obtain ⟨_, _, f⟩ := f
  obtain rfl := hfs
  obtain rfl := hft
  obtain ⟨z, i, j, e⟩ := exists_glue_total hA hc x y f
  exact ⟨z, ⟨_, x, i⟩, ⟨_, y, j⟩, rfl, rfl, rfl, rfl, rfl, (Mor.comp_mk _ f rfl).trans e⟩

end Chains

end HigherCat.GammaFibred
