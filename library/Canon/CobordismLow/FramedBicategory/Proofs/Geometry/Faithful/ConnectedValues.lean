import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Forests
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ReachesAbove
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.SecondPiece
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# A connected value is a connected composite

A vertical composite has points as soon as a factor has them. A closing with points beside another
one is connected only if the other has none, and the product of two closed cells with points is not
connected. Composing with an invertible cell keeps connectedness. So if a monoidal functor to
closed framed curves carries connected composites to cells with points, a value of a forest goes to
a connected cell only if the forest is one connected composite on all legs.

## Main definitions

* `CobordismLow.FramedTwoCell.HasPoints`: a cell with a representative with points.
* `CobordismLow.FramedTwoCell.HasConnectedRep`: a cell with a connected representative.

## Main results

* `CobordismLow.FramedFrobenius.exists_eval_eq_of_connected`
* `CobordismLow.FramedFrobenius.exists_map_eval_eq`
-/

open Set CategoryTheory MonoidalCategory

noncomputable section

namespace CobordismLow

open FramedSurface

/-- Equivalent surfaces both have points or neither. -/
theorem FramedSurface.IsEquivalent.nonempty {S T : FramedSurface} (h : S.IsEquivalent T)
    (hS : S.carrier.Nonempty) : T.carrier.Nonempty := by
  obtain ⟨K, -, f, g, hfg⟩ := h
  exact hS.elim fun p hp ↦ ⟨f p, hfg.mapsTo hp⟩

namespace FramedTwoBordism

variable {X Y : FramedPoints} {M N P : FramedBordism X Y} {S : FramedTwoBordism M N}
  {T : FramedTwoBordism N P} {U : FramedTwoBordism M P}

/-- A vertical composite has points if the lower factor has. -/
theorem IsVertComp.nonempty_of_left (h : S.IsVertComp T U) (hS : S.toSurface.carrier.Nonempty) :
    U.toSurface.carrier.Nonempty := by
  obtain ⟨c, k₁, k₂, hk, hSN, -, hUS, -⟩ := h
  obtain ⟨p, hp⟩ := hS
  rcases lt_or_ge p.1 k₂ with hlt | hge
  · exact ⟨p, (hUS p hlt).1.2 hp⟩
  · obtain ⟨k, hk₁, hk₂⟩ := exists_between hk
    have hN := (N.isHeightInvariant.mem_iff k p).1 ((hSN p (hk.trans_le hge)).1.1 hp)
    exact ⟨(k, p.2), (hUS _ hk₂).1.2 ((hSN (k, p.2) hk₁).1.2 hN)⟩

/-- A vertical composite has points if the upper factor has. -/
theorem IsVertComp.nonempty_of_right (h : S.IsVertComp T U) (hT : T.toSurface.carrier.Nonempty) :
    U.toSurface.carrier.Nonempty := by
  obtain ⟨c, k₁, k₂, hk, -, hTN, -, hUT⟩ := h
  obtain ⟨p, hp⟩ := hT
  set q : SurfaceSpace := p + (c, (0, 0))
  have hq : q ∈ (T.toSurface.translate c 0).carrier :=
    show q - (c, ((0, 0) : ℝ × Ambient)) ∈ T.toSurface.carrier by rwa [add_sub_cancel_right]
  rcases lt_or_ge k₁ q.1 with hlt | hge
  · exact ⟨q, (hUT q hlt).1.2 hq⟩
  · obtain ⟨k, hk₁, hk₂⟩ := exists_between hk
    have hN := (N.isHeightInvariant.mem_iff k q).1 ((hTN q (hge.trans_lt hk)).1.1 hq)
    exact ⟨(k, q.2), (hUT _ hk₁).1.2 ((hTN (k, q.2) hk₂).1.2 hN)⟩

/-- A vertical composite over a line without points of two factors with points is not
connected. -/
theorem IsVertComp.not_isConnected (h : S.IsVertComp T U) (hN : N.toSurface.carrier = ∅)
    (hS : S.toSurface.carrier.Nonempty) (hT : T.toSurface.carrier.Nonempty) :
    ¬IsConnected U.toSurface.carrier := by
  intro hU
  obtain ⟨c, k₁, k₂, hk, hSN, hTN, hUS, hUT⟩ := h
  have hno : ∀ q, q ∉ N.toSurface.carrier := fun q ↦ hN ▸ notMem_empty q
  obtain ⟨p, hp⟩ := hS
  obtain ⟨r, hr⟩ := hT
  set q : SurfaceSpace := r + (c, (0, 0))
  have hq : q ∈ (T.toSurface.translate c 0).carrier :=
    show q - (c, ((0, 0) : ℝ × Ambient)) ∈ T.toSurface.carrier by rwa [add_sub_cancel_right]
  have hp₁ : p.1 ≤ k₁ := not_lt.1 fun h ↦ hno p ((hSN p h).1.1 hp)
  have hq₂ : k₂ ≤ q.1 := not_lt.1 fun h ↦ hno q ((hTN q h).1.1 hq)
  obtain ⟨k, hk₁, hk₂⟩ := exists_between hk
  obtain ⟨x, hx, hxk⟩ := hU.isPreconnected.intermediate_value
    ((hUS p (hp₁.trans_lt hk)).1.2 hp) ((hUT q (hk.trans_le hq₂)).1.2 hq)
    continuous_fst.continuousOn ⟨hp₁.trans hk₁.le, hk₂.le.trans hq₂⟩
  exact hno x ((hSN x (show k₁ < x.1 from hk₁.trans_eq hxk.symm)).1.1
    ((hUS x (show x.1 < k₂ from hxk.trans_lt hk₂)).1.1 hx))

end FramedTwoBordism

/-- The monoidal category of closed framed 1-bordisms. -/
private abbrev Closed := ((FramedPoints.empty : FramedPoints) ⟶ FramedPoints.empty)

namespace FramedTwoCell

variable {X Y : FramedPoints} {M N P : FramedBordism X Y}

/-- A cell one of whose representatives has points; then all of them have. -/
def HasPoints (f : FramedTwoCell M N) : Prop :=
  ∃ S, mk S = f ∧ S.toSurface.carrier.Nonempty

/-- A cell one of whose representatives is connected; then all of them are. -/
def HasConnectedRep (f : FramedTwoCell M N) : Prop :=
  ∃ S, mk S = f ∧ IsConnected S.toSurface.carrier

/-- All representatives of a cell with points have points. -/
theorem hasPoints_mk_iff {S : FramedTwoBordism M N} :
    HasPoints (mk S) ↔ S.toSurface.carrier.Nonempty :=
  ⟨fun ⟨_, h, hT⟩ ↦ (mk_eq_mk_iff.1 h).nonempty hT, fun h ↦ ⟨S, rfl, h⟩⟩

/-- All representatives of a cell with a connected one are connected. -/
theorem hasConnectedRep_mk_iff {S : FramedTwoBordism M N} :
    HasConnectedRep (mk S) ↔ IsConnected S.toSurface.carrier :=
  ⟨fun ⟨_, h, hT⟩ ↦ ⟨(mk_eq_mk_iff.1 h).nonempty hT.nonempty,
    FramedSurface.IsEquivalent.isPreconnected (mk_eq_mk_iff.1 h) hT.isPreconnected⟩,
    fun h ↦ ⟨S, rfl, h⟩⟩

/-- A connected cell has points. -/
theorem HasConnectedRep.hasPoints {f : FramedTwoCell M N} : HasConnectedRep f → HasPoints f :=
  fun ⟨S, h, hS⟩ ↦ ⟨S, h, hS.nonempty⟩

/-- A composite has points if its first factor has. -/
theorem HasPoints.comp_right {f : M ⟶ N} (h : HasPoints f) (g : N ⟶ P) : HasPoints (f ≫ g) := by
  obtain ⟨S, rfl, hS⟩ := h
  obtain ⟨T, rfl⟩ := exists_rep g
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  exact ⟨U, (vcomp_mk hU).symm, hU.nonempty_of_left hS⟩

/-- A composite has points if its second factor has. -/
theorem HasPoints.comp_left {g : N ⟶ P} (h : HasPoints g) (f : M ⟶ N) : HasPoints (f ≫ g) := by
  obtain ⟨T, rfl, hT⟩ := h
  obtain ⟨S, rfl⟩ := exists_rep f
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  exact ⟨U, (vcomp_mk hU).symm, hU.nonempty_of_right hT⟩

/-- Cells with points compose over a line without points to a cell that is not connected. -/
theorem not_hasConnectedRep_comp (hN : N.toSurface.carrier = ∅) {f : M ⟶ N} {g : N ⟶ P}
    (hf : HasPoints f) (hg : HasPoints g) : ¬HasConnectedRep (f ≫ g) := by
  obtain ⟨S, rfl, hS⟩ := hf
  obtain ⟨T, rfl, hT⟩ := hg
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  intro h
  change HasConnectedRep ((mk S).vcomp (mk T)) at h
  rw [vcomp_mk hU, hasConnectedRep_mk_iff] at h
  exact hU.not_isConnected hN hS hT h

/-- An invertible cell to a line without points has no points. -/
theorem not_hasPoints_iso (hN : N.toSurface.carrier = ∅) (e : M ≅ N) : ¬HasPoints e.hom :=
  fun h ↦ by
    have h' := h.comp_left e.inv
    rw [e.inv_hom_id] at h'
    exact (hasPoints_mk_iff.1 h').ne_empty hN

/-- An invertible cell before a connected cell gives a connected cell. -/
theorem HasConnectedRep.iso_comp {g : N ⟶ P} (hg : HasConnectedRep g) (e : M ≅ N) :
    HasConnectedRep (e.hom ≫ g) := by
  obtain ⟨T, rfl, hT⟩ := hg
  obtain ⟨S, hS⟩ := exists_rep e.hom
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  refine ⟨U, ?_, hU.nonempty_of_right hT.nonempty,
    hU.isPreconnected (reachesAbove_of_isIso e.hom S hS) hT.isPreconnected⟩
  rw [← hS]
  exact (vcomp_mk hU).symm

/-- The empty line has no points. -/
theorem carrier_tensorUnit : (𝟙_ Closed).toSurface.carrier = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hq ↦ Finset.notMem_empty _ hq

variable {P Q R : Closed}

/-- A closing with points beside a cell has points. -/
theorem HasPoints.whiskerRight {f : P ⟶ 𝟙_ Closed} (hf : HasPoints f)
    (θ : 𝟙_ Closed ⊗ Q ⟶ R) : HasPoints (f ▷ Q ≫ θ) := by
  obtain ⟨S₁, rfl, hS₁⟩ := hf
  obtain ⟨S₂, rfl⟩ := exists_rep θ
  obtain ⟨W, T, W₂, V, hW, hT, -⟩ := FramedTwoBordism.exists_pieces S₁ S₂
  obtain ⟨O, hO, -, hres, -⟩ := FramedTwoBordism.exists_firstPiece hW hT
  refine ⟨T, ((congrArg (vcomp · (mk S₂)) (whiskerRight_mk hW)).trans (vcomp_mk hT)).symm, ?_⟩
  obtain ⟨p, hp⟩ := hS₁
  rw [← hres, mem_restrict] at hp
  exact ⟨p, hp.1⟩

/-- A closing with points beside a cell is connected only if the cell has no points. -/
theorem not_hasPoints_of_connected {f : P ⟶ 𝟙_ Closed} (hf : HasPoints f)
    (θ : 𝟙_ Closed ⊗ Q ⟶ R) (h : HasConnectedRep (f ▷ Q ≫ θ)) : ¬HasPoints θ := by
  obtain ⟨S₁, rfl, hS₁⟩ := hf
  obtain ⟨S₂, rfl⟩ := exists_rep θ
  obtain ⟨W, T, W₂, V, hW, hT, -, hV, hag, hsub⟩ := FramedTwoBordism.exists_pieces S₁ S₂
  obtain ⟨O, hO, hcl, hres, -⟩ := FramedTwoBordism.exists_firstPiece hW hT
  rw [show (mk S₁ ▷ Q ≫ mk S₂ : P ⊗ Q ⟶ R) = mk T from
    (congrArg (vcomp · (mk S₂)) (whiskerRight_mk hW)).trans (vcomp_mk hT),
    hasConnectedRep_mk_iff] at h
  obtain ⟨p, hp⟩ := hS₁
  rw [← hres, mem_restrict] at hp
  rw [hasPoints_mk_iff]
  intro hS₂
  obtain ⟨q, hq⟩ := hV.nonempty_of_right hS₂
  have hqT := (hag q (hsub hq)).1.1 hq
  exact hsub hq (hres ▸ (mem_restrict hO).2 ⟨hqT,
    (mem_iff_of_isPreconnected hO hcl h.isPreconnected Subset.rfl hp.1 hqT).1 hp.2⟩)

end FramedTwoCell

namespace FramedFrobenius

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C) (Φ : C ⥤ Closed) [Φ.Monoidal]

open Functor.Monoidal Functor.OplaxMonoidal Functor.LaxMonoidal FramedTwoCell

/-- If no leg is left out, all legs are selected and taking them to the front does nothing. -/
theorem extract_of_selected_eq_nil : ∀ (ps : List ℤ) (m : Fin ps.length → Bool)
    (h : selected ps (not ∘ m) = []), ∃ e : selected ps m = ps,
      (F.extract ps m).hom = eqToHom (congrArg F.legsObj e.symm) ≫ (ρ_ _).inv ≫
        _ ◁ eqToHom (congrArg F.legsObj h.symm)
  | [], _, _ => ⟨rfl, by
      change (λ_ (𝟙_ C)).inv = 𝟙 (𝟙_ C) ≫ (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ 𝟙 (𝟙_ C)
      simp [unitors_inv_equal]⟩
  | p :: ps, m, h => by
    have hm : m 0 = true := by
      cases hb : m 0 with
      | true => rfl
      | false => simp [selected, consIf, hb] at h
    have h' : selected ps (not ∘ m ∘ Fin.succ) = [] := by
      simpa [selected, consIf, hm, Function.comp_assoc] using h
    obtain ⟨e, he⟩ := extract_of_selected_eq_nil ps (m ∘ Fin.succ) h'
    have key : ∀ {S R : List ℤ} (i : F.legsObj ps ≅ F.legsObj S ⊗ F.legsObj R) (e : S = ps)
        (hR : R = []) (_ : i.hom = eqToHom (congrArg F.legsObj e.symm) ≫ (ρ_ _).inv ≫
          _ ◁ eqToHom (congrArg F.legsObj hR.symm)) (b : Bool) (hb : b = true),
        ∃ (e' : consIf b p S = p :: ps) (hR' : consIf (!b) p R = []),
          (F.extractCons p i b).hom = eqToHom (congrArg F.legsObj e'.symm) ≫ (ρ_ _).inv ≫
            _ ◁ eqToHom (congrArg F.legsObj hR'.symm) := by
      intro S R i e hR hi b hb
      subst e hR hb
      refine ⟨rfl, rfl, ?_⟩
      change i.hom = 𝟙 _ ≫ (ρ_ (F.legsObj S)).inv ≫ F.legsObj S ◁ 𝟙 (𝟙_ C) at hi
      change F.X p ◁ i.hom ≫ (α_ (F.X p) (F.legsObj S) (𝟙_ C)).inv =
        𝟙 _ ≫ (ρ_ (F.X p ⊗ F.legsObj S)).inv ≫ (F.X p ⊗ F.legsObj S) ◁ 𝟙 (𝟙_ C)
      simp [hi]
    obtain ⟨e', hR', he'⟩ := key (F.extract ps (m ∘ Fin.succ)) e h' he (m 0) hm
    exact ⟨e', he'⟩

/-- A component with all legs beside nothing is a connected composite. -/
theorem exists_attach_eq_eval {p : ℤ} {ps : List ℤ} (m : Fin ps.length → Bool)
    (x : HandleMoves.Params (Fin (p :: selected ps m).length))
    (hx : 2 * (x.handles.length : ℤ) + (p :: selected ps m).sum = 2)
    (h : selected ps (not ∘ m) = []) :
    ∃ y hy, F.attach m x hx (eqToHom (congrArg F.legsObj h)) = F.eval (p :: ps) y hy := by
  obtain ⟨e, he⟩ := F.extract_of_selected_eq_nil ps m h
  have key : ∀ {S R : List ℤ} (e : S = ps) (hR : R = [])
      (x : HandleMoves.Params (Fin (p :: S).length))
      (hx : 2 * (x.handles.length : ℤ) + (p :: S).sum = 2),
      ∃ y hy, (F.X p ◁ (eqToHom (congrArg F.legsObj e.symm) ≫ (ρ_ _).inv ≫
        _ ◁ eqToHom (congrArg F.legsObj hR.symm))) ≫ (α_ _ _ _).inv ≫
          (F.eval (p :: S) x hx ▷ F.legsObj R) ≫ (λ_ _).hom ≫
            eqToHom (congrArg F.legsObj hR) = F.eval (p :: ps) y hy := by
    intro S R e hR x' hx'
    cases hR
    cases e
    exact ⟨x', hx', by simp [legsObj, unitors_equal]⟩
  rw [attach, he]
  exact key e h x hx

variable {F Φ}
variable (hpts : ∀ (ps : List ℤ) (x : HandleMoves.Params (Fin ps.length))
    (hx : 2 * (x.handles.length : ℤ) + ps.sum = 2), HasPoints (Φ.map (F.eval ps x hx) ≫ η Φ))

/-- The image of a component beside the rest, as a closing beside the image of the rest. -/
theorem map_attach {p : ℤ} {ps : List ℤ} (m : Fin ps.length → Bool)
    (x : HandleMoves.Params (Fin (p :: selected ps m).length))
    (hx : 2 * (x.handles.length : ℤ) + (p :: selected ps m).sum = 2)
    (b : F.legsObj (selected ps (not ∘ m)) ⟶ 𝟙_ C) :
    Φ.map (F.attach m x hx b) ≫ η Φ =
      (Φ.map (F.X p ◁ (F.extract ps m).hom ≫ (α_ _ _ _).inv) ≫ δ Φ _ _) ≫
        (Φ.map (F.eval _ x hx) ≫ η Φ) ▷ Φ.obj (F.legsObj (selected ps (not ∘ m))) ≫
          (λ_ _).hom ≫ Φ.map b ≫ η Φ := by
  simp only [attach, Functor.map_comp, Category.assoc]
  rw [map_whiskerRight, map_leftUnitor]
  simp only [Category.assoc, μ_δ_assoc, MonoidalCategory.comp_whiskerRight_assoc]

include hpts

/-- The image of a component beside the rest has points. -/
theorem hasPoints_map_attach {p : ℤ} {ps : List ℤ} (m : Fin ps.length → Bool)
    (x : HandleMoves.Params (Fin (p :: selected ps m).length))
    (hx : 2 * (x.handles.length : ℤ) + (p :: selected ps m).sum = 2)
    (b : F.legsObj (selected ps (not ∘ m)) ⟶ 𝟙_ C) :
    HasPoints (Φ.map (F.attach m x hx b) ≫ η Φ) := by
  rw [map_attach]
  exact ((hpts _ x hx).whiskerRight _).comp_left _

/-- The image of tori is without points only if there is no torus. -/
theorem eq_nil_of_not_hasPoints {l : List (ℤ × ℤ)}
    (h : ¬HasPoints (Φ.map (F.tori l) ≫ η Φ)) : l = [] := by
  cases l with
  | nil => rfl
  | cons t l =>
    refine absurd ?_ h
    rw [show Φ.map (F.tori (t :: l)) ≫ η Φ =
        (Φ.map (F.torus t) ≫ η Φ) ≫ ε Φ ≫ Φ.map (F.tori l) ≫ η Φ by
      simp [tori, Functor.map_comp]]
    exact (hpts [] _ _).comp_right _

/-- A forest whose value goes to a cell without points is empty. -/
theorem value_of_not_hasPoints : ∀ {ps : List ℤ} (T : Forest ps),
    ¬HasPoints (Φ.map (T.value F) ≫ η Φ) →
      ∃ h : ps = [], T.value F = eqToHom (congrArg F.legsObj h)
  | _, .closed l, hl => by
    obtain rfl := eq_nil_of_not_hasPoints hpts hl
    exact ⟨rfl, rfl⟩
  | _, .node m x hx rest, hT => absurd (hasPoints_map_attach hpts m x hx _) hT

/-- A forest whose value goes to a connected cell is one connected composite. -/
theorem exists_eval_eq_of_connected : ∀ {ps : List ℤ} (T : Forest ps),
    HasConnectedRep (Φ.map (T.value F) ≫ η Φ) → ∃ x hx, T.value F = F.eval ps x hx
  | _, .closed [], hT => by
    simp only [Forest.value, tori, CategoryTheory.Functor.map_id, Category.id_comp] at hT
    exact absurd hT.hasPoints (not_hasPoints_iso carrier_tensorUnit (εIso Φ).symm)
  | _, .closed (t :: l), hT => by
    have e : Φ.map ((Forest.closed (t :: l)).value F) ≫ η Φ =
        ((Φ.map (F.torus t) ≫ η Φ) ≫ ε Φ ≫ Φ.map (F.tori l) ≫ η Φ) := by
      simp [Forest.value, tori, Functor.map_comp]
    rw [e, ← Category.assoc _ (ε Φ), ← Category.assoc] at hT
    obtain rfl : l = [] := eq_nil_of_not_hasPoints hpts fun hl ↦ by
      rw [Category.assoc, Category.assoc] at hT
      exact not_hasConnectedRep_comp carrier_tensorUnit (hpts [] _ _) (hl.comp_left _) hT
    exact ⟨⟨[t], Fin.elim0⟩, by simp, Category.comp_id _⟩
  | _, .node (p := p) m x hx rest, hT => by
    simp only [Forest.value, map_attach] at hT
    let e := Φ.mapIso (whiskerLeftIso (F.X p) (F.extract _ m) ≪≫ (α_ _ _ _).symm) ≪≫
      (μIso Φ _ _).symm
    have he : e.hom = Φ.map (F.X p ◁ (F.extract _ m).hom ≫ (α_ _ _ _).inv) ≫ δ Φ _ _ := by
      simp [e]
    rw [← he] at hT
    have hc := hT.iso_comp e.symm
    rw [Iso.symm_hom, e.inv_hom_id_assoc] at hc
    have hrest : ¬HasPoints (Φ.map (rest.value F) ≫ η Φ) := fun hr ↦
      not_hasPoints_of_connected (hpts _ x hx) _ hc (hr.comp_left _)
    obtain ⟨h, e⟩ := value_of_not_hasPoints hpts rest hrest
    simp only [Forest.value, e]
    exact F.exists_attach_eq_eval m x hx h

/-- If every value of the functor on co-states is the value of a forest and every cell is a value,
a connected cell is the image of a connected composite. -/
theorem exists_map_eval_eq {ps : List ℤ}
    (hforest : ∀ f : F.legsObj ps ⟶ 𝟙_ C, ∃ T : Forest ps, T.value F = f)
    (hsurj : Function.Surjective (Φ.map : (F.legsObj ps ⟶ 𝟙_ C) → _))
    {M : Closed} (e : M ≅ Φ.obj (F.legsObj ps)) {c : M ⟶ 𝟙_ Closed} (hc : HasConnectedRep c) :
    ∃ x hx, e.hom ≫ Φ.map (F.eval ps x hx) ≫ η Φ = c := by
  obtain ⟨f, hf⟩ := hsurj (e.inv ≫ c ≫ ε Φ)
  obtain ⟨T, rfl⟩ := hforest f
  have hf' : Φ.map (T.value F) ≫ η Φ = e.inv ≫ c := by simp [hf]
  obtain ⟨x, hx, hT⟩ := exists_eval_eq_of_connected hpts T (hf' ▸ hc.iso_comp e.symm)
  exact ⟨x, hx, by rw [← hT, hf', e.hom_inv_id_assoc]⟩

end FramedFrobenius

end CobordismLow
