import Canon.ClassicalLanglands.ChernClass.CocycleLine
import Canon.ClassicalLanglands.VectorBundle.DualDet
import Canon.Lemmas.ClassicalLanglands.ChernClass.Product

/-!
# The first Chern class of the dual of a line bundle

The coordinate of a section in a frame of a module is a frame of the dual. So the dual of a line
bundle is a line bundle, evaluation pairs the two into the structure sheaf, and the class of the
dual is minus the class of the bundle.

## Main results

* `ClassicalLanglands.hasFrames_dual`: the dual of a line bundle is a line bundle.
* `ClassicalLanglands.chernClass_dual`: its class is minus the class of the bundle.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {L : X.left.Modules}

section Frame

variable {V : X.left.Opens} {e : Γ(L, V)} (he : IsFrame L e)

/-- The coordinates of the sections over an open in a frame. -/
def IsFrame.coordinate {W : X.left.Opens} (h : W ≤ V) : Γ(L, W) ≃ₗ[Γ(X.left, W)] Γ(X.left, W) :=
  (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton Γ(X.left, W) Γ(L, W) (L.presheaf.map (homOfLE h).op e))
    (he W h)).symm

/-- A section is its coordinate times the frame. -/
theorem IsFrame.coordinate_smul {W : X.left.Opens} (h : W ≤ V) (m : Γ(L, W)) :
    he.coordinate h m • L.presheaf.map (homOfLE h).op e = m :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton Γ(X.left, W) Γ(L, W) (L.presheaf.map (homOfLE h).op e))
    (he W h)) m

/-- The coordinate of a multiple of the frame is the factor. -/
theorem IsFrame.coordinate_eq {W : X.left.Opens} (h : W ≤ V) {m : Γ(L, W)} {a : Γ(X.left, W)}
    (hm : a • L.presheaf.map (homOfLE h).op e = m) : he.coordinate h m = a :=
  (he W h).1 ((he.coordinate_smul h m).trans hm.symm)

/-- The **dual frame**: the coordinate in a frame. -/
def IsFrame.dualFrame : Γ(Scheme.Modules.dual L, V) :=
  (⟨fun W => (he.coordinate W.2).toLinearMap, fun W T hW h m => by
    refine (he.coordinate_eq _ ?_).symm
    conv_rhs => rw [← he.coordinate_smul hW m]
    exact (congrArg _ (map_map_sections hW h e).symm).trans (L.map_smul (homOfLE h) _ _).symm⟩ :
    Scheme.Modules.functionals L V)

/-- The coordinate in a frame is a frame of the dual. -/
theorem IsFrame.isFrame_dualFrame : IsFrame (Scheme.Modules.dual L) he.dualFrame := by
  intro W h
  have hone : he.coordinate h (L.presheaf.map (homOfLE h).op e) = 1 :=
    he.coordinate_eq h (one_smul _ _)
  refine ⟨fun a b hab => ?_, fun φ => ?_⟩
  · have key := congrArg (fun ψ : Scheme.Modules.functionals L W =>
      ψ.1 ⟨W, le_rfl⟩ (L.presheaf.map (homOfLE h).op e)) hab
    change restrictFun (le_refl W) a * he.coordinate h _ =
      restrictFun (le_refl W) b * he.coordinate h _ at key
    rwa [hone, mul_one, mul_one, restrictFun_self, restrictFun_self] at key
  · let ψ : Scheme.Modules.functionals L W := φ
    refine ⟨ψ.1 ⟨W, le_rfl⟩ (L.presheaf.map (homOfLE h).op e), Subtype.ext (funext fun T =>
      LinearMap.ext fun m => ?_)⟩
    change restrictFun T.2 (ψ.1 ⟨W, le_rfl⟩ (L.presheaf.map (homOfLE h).op e)) *
      he.coordinate (T.2.trans h) m = ψ.1 T m
    conv_rhs => rw [← he.coordinate_smul (T.2.trans h) m, map_smul]
    rw [smul_eq_mul, mul_comm]
    exact congrArg _ ((ψ.2 W T.1 le_rfl T.2 _).trans
      (congrArg (ψ.1 T) (map_map_sections h T.2 e)))

end Frame

/-- The dual of a line bundle is a line bundle. -/
theorem hasFrames_dual (hL : HasFrames L) : HasFrames (Scheme.Modules.dual L) := fun x => by
  obtain ⟨V, hx, e, he⟩ := hL x
  exact ⟨V, hx, he.dualFrame, he.isFrame_dualFrame⟩

/-- Evaluation pairs a line bundle and its dual into the structure sheaf. -/
theorem isFramePairing_eval :
    IsFramePairing (L := L) (L' := Scheme.Modules.dual L)
      (L'' := SheafOfModules.unit X.left.ringCatSheaf) fun V a φ =>
        ((φ : Scheme.Modules.functionals L V).1 ⟨V, le_rfl⟩ a : Γ(X.left, V)) where
  map_apply {V W} h a φ := (φ : Scheme.Modules.functionals L V).2 V W le_rfl h a
  smul_smul_apply {V} r s a φ := by
    let ψ : Scheme.Modules.functionals L V := φ
    change restrictFun (le_refl V) s * ψ.1 ⟨V, le_rfl⟩ (r • a) = (r * s) * ψ.1 ⟨V, le_rfl⟩ a
    rw [restrictFun_self, map_smul, smul_eq_mul]
    ring
  isFrame {V} a φ ha hφ := by
    obtain ⟨g, hg⟩ := ha.isFrame_dualFrame.exists_unit hφ
    have hid : L.presheaf.map (homOfLE (le_refl V)).op a = a := by
      rw [show (homOfLE (le_refl V)).op = 𝟙 _ from rfl, L.presheaf.map_id]
      rfl
    have key : (φ : Scheme.Modules.functionals L V).1 ⟨V, le_rfl⟩ a = g := by
      rw [hg]
      change restrictFun (le_refl V) (g : Γ(X.left, V)) * ha.coordinate (le_refl V) a = g
      rw [ha.coordinate_eq (le_refl V) ((one_smul _ _).trans hid), restrictFun_self, mul_one]
    intro W h
    change Function.Bijective fun b : Γ(X.left, W) =>
      b * restrictFun h ((φ : Scheme.Modules.functionals L V).1 ⟨V, le_rfl⟩ a)
    rw [key]
    exact ((g.isUnit.map (restrictFun h)).unit.mulRight).bijective

variable [CharZero k]

/-- **The class of the dual** of a line bundle is minus the class of the bundle. -/
theorem chernClass_dual (hL : HasFrames L) :
    chernClass X (Scheme.Modules.dual L) (hasFrames_dual hL) = -chernClass X L hL := by
  let O : X.left.Modules := SheafOfModules.unit X.left.ringCatSheaf
  have hO : HasFrames O := fun _ => ⟨⊤, trivial, (1 : Γ(X.left, ⊤)), fun W h => by
    change Function.Bijective fun a : Γ(X.left, W) => a * restrictFun h 1
    simp only [map_one, mul_one]
    exact Function.bijective_id⟩
  have hmul : IsFramePairing (L := O) (L' := O) (L'' := O) fun V a b =>
      (show Γ(X.left, V) from a) * (show Γ(X.left, V) from b) :=
    { map_apply := fun h a b => map_mul (restrictFun h) (show Γ(X.left, _) from a) b
      smul_smul_apply := fun r s a b =>
        mul_mul_mul_comm r (show Γ(X.left, _) from a) s (show Γ(X.left, _) from b)
      isFrame := fun {V} a b ha hb W h => by
        refine (congrArg Function.Bijective (funext fun c => ?_)).mp ((hb W h).comp (ha W h))
        change c * restrictFun h (show Γ(X.left, V) from a) * restrictFun h _ =
          c * restrictFun h (_ * _)
        rw [map_mul, mul_assoc] }
  have h0 : chernClass X O hO = 0 := add_eq_left.1 (chernClass_eq_add hmul hO hO hO).symm
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← chernClass_eq_add isFramePairing_eval hL (hasFrames_dual hL) hO, h0]

end ClassicalLanglands
