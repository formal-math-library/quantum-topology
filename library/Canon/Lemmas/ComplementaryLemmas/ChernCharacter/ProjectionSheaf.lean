import Canon.Lemmas.ClassicalLanglands.CurveBridge.LocalFrame
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.CharacterBundle
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The line bundle of a projection of the plane

An idempotent two by two matrix `(a, b; c, 1 - a)` of functions on a scheme projects the free sheaf
of rank two onto a direct summand, the sheaf of its images, which is locally free of rank one.

## Main results

* `ComplementaryLemmas.ChernCharacter.exists_projectionSheaf`: the sheaf of the images.
* `ComplementaryLemmas.ChernCharacter.isLocallyFreeOfRank_projectionSheaf`: it is locally free of rank one.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme ClassicalLanglands.CurveBridge

noncomputable section

namespace ComplementaryLemmas.ChernCharacter

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

theorem unitMul_comp_unitMul (f g : Γ(X, ⊤)) :
    Modules.unitMul f ≫ Modules.unitMul g = Modules.unitMul (f * g) := by
  refine Modules.hom_ext _ _ fun W => ?_
  ext x
  change X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op g *
    (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op f * (show Γ(X, W) from x)) =
      X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (f * g) * (show Γ(X, W) from x)
  rw [map_mul]
  ring

theorem unitMul_add (f g : Γ(X, ⊤)) :
    Modules.unitMul (f + g) = Modules.unitMul f + Modules.unitMul g := by
  refine Modules.hom_ext _ _ fun W => ?_
  ext x
  change X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (f + g) * (show Γ(X, W) from x) =
    X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op f * (show Γ(X, W) from x) +
      X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op g * (show Γ(X, W) from x)
  rw [map_add, add_mul]

/-- The coordinates of the image of a unit vector. -/
theorem app_app_one {E : X.Modules} {φ : E ⟶ SheafOfModules.unit X.ringCatSheaf}
    {u : SheafOfModules.unit X.ringCatSheaf ⟶ E} {f : Γ(X, ⊤)} (h : u ≫ φ = Modules.unitMul f) :
    Modules.Hom.app φ ⊤ (Modules.Hom.app u ⊤ (1 : Γ(X, ⊤))) = f := by
  refine (ConcreteCategory.congr_hom (congrArg (Modules.Hom.app · ⊤) h) _).trans ?_
  change X.presheaf.map (𝟙 _) f * 1 = f
  rw [mul_one, X.presheaf.map_id, CommRingCat.id_apply]

/-- **The sheaf of the images** of the idempotent matrix `(a, b; c, 1 - a)`, with the coordinates
`φ` and `ψ` and the images `u` and `v` of the two unit vectors. -/
theorem exists_projectionSheaf {a b c : Γ(X, ⊤)} (h : a * (1 - a) = b * c) :
    ∃ (E : X.Modules) (φ ψ : E ⟶ SheafOfModules.unit X.ringCatSheaf)
      (u v : SheafOfModules.unit X.ringCatSheaf ⟶ E), φ ≫ u + ψ ≫ v = 𝟙 E ∧
        u ≫ φ = Modules.unitMul a ∧ u ≫ ψ = Modules.unitMul c ∧
        v ≫ φ = Modules.unitMul b ∧ v ≫ ψ = Modules.unitMul (1 - a) := by
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let A (f : Γ(X, ⊤)) : O ⟶ O := Modules.unitMul f
  let P : O ⊞ O ⟶ O ⊞ O := biprod.desc (biprod.lift (A a) (A c)) (biprod.lift (A b) (A (1 - a)))
  have h1 : biprod.inl ≫ P = A a ≫ biprod.inl + A c ≫ biprod.inr := by
    rw [biprod.inl_desc, biprod.lift_eq]
  have h2 : biprod.inr ≫ P = A b ≫ biprod.inl + A (1 - a) ≫ biprod.inr := by
    rw [biprod.inr_desc, biprod.lift_eq]
  have hA (f g f' g' k : Γ(X, ⊤)) (hk : f * g + f' * g' = k) : A f ≫ A g + A f' ≫ A g' = A k :=
    by rw [unitMul_comp_unitMul, unitMul_comp_unitMul, ← unitMul_add, hk]
  have key (f g f' g' : Γ(X, ⊤)) (hf : f * a + g * b = f') (hg : f * c + g * (1 - a) = g') :
      A f ≫ biprod.inl ≫ P + A g ≫ biprod.inr ≫ P = A f' ≫ biprod.inl + A g' ≫ biprod.inr := by
    rw [h1, h2, ← hA f a g b f' hf, ← hA f c g (1 - a) g' hg]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    abel
  have hP : P ≫ P = P := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [reassoc_of% h1, h1, Preadditive.add_comp, Category.assoc, Category.assoc]
      exact key _ _ _ _ (by linear_combination -h) (by ring)
    · rw [reassoc_of% h2, h2, Preadditive.add_comp, Category.assoc, Category.assoc]
      exact key _ _ _ _ (by ring) (by linear_combination -h)
  obtain ⟨E, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split _ P hP
  refine ⟨E, i ≫ biprod.fst, i ≫ biprod.snd, biprod.inl ≫ e, biprod.inr ≫ e, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : i ≫ 𝟙 (O ⊞ O) ≫ e = 𝟙 E := by rw [Category.id_comp, hi]
    rw [← biprod.total] at h3
    simpa only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc] using h3
  all_goals
    rw [Category.assoc, reassoc_of% he]
    first | rw [reassoc_of% h1] | rw [reassoc_of% h2]
    simp [A, O]

/-- The image of a unit vector is a frame where its coordinate is invertible. -/
theorem isFrame_app_one {a b d : Γ(X, ⊤)} {E : X.Modules}
    {φ ψ : E ⟶ SheafOfModules.unit X.ringCatSheaf} {u v : SheafOfModules.unit X.ringCatSheaf ⟶ E}
    (h : φ ≫ u + ψ ≫ v = 𝟙 E) (ha : u ≫ φ = Modules.unitMul a) (hb : v ≫ φ = Modules.unitMul b)
    (hd : v ≫ ψ = Modules.unitMul d) (had : a + d = 1) {U : X.Opens}
    (hU : IsUnit (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a)) :
    IsFrame E fun _ : Fin 1 => Modules.Hom.app u U (1 : Γ(X, U)) := by
  intro W hW
  have hf : frameMap E (fun _ : Fin 1 => Modules.Hom.app u U (1 : Γ(X, U))) hW =
      fun x : Fin 1 → Γ(X, W) => Modules.Hom.app u W (x 0) := funext fun x => by
    have h1 : E.res hW (Modules.Hom.app u U (1 : Γ(X, U))) = Modules.Hom.app u W (1 : Γ(X, W)) :=
      (Modules.res_app u hW _).trans (congrArg (Modules.Hom.app u W)
        (map_one (X.presheaf.map (homOfLE hW).op).hom))
    refine (Fin.sum_univ_one _).trans ((congrArg (x 0 • ·) h1).trans
      ((Modules.Hom.app_smul u (x 0) _).symm.trans ?_))
    exact congrArg (Modules.Hom.app u W) (mul_one (x 0))
  rw [hf]
  let r : Γ(X, ⊤) →+* Γ(X, W) := (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
  have hr : IsUnit (r a) := by
    have h1 := hU.map (X.presheaf.map (homOfLE hW).op).hom
    rwa [← CommRingCat.comp_apply, ← Functor.map_comp] at h1
  let p : Γ(X, W) →+ Γ(E, W) := (Modules.Hom.app u W).hom
  let q : Γ(X, W) →+ Γ(E, W) := (Modules.Hom.app v W).hom
  let f : Γ(E, W) →+ Γ(X, W) := (Modules.Hom.app φ W).hom
  let g : Γ(E, W) →+ Γ(X, W) := (Modules.Hom.app ψ W).hom
  have hfp (x) : f (p x) = r a * x :=
    ConcreteCategory.congr_hom (congrArg (Modules.Hom.app · W) ha) x
  have hfq (x) : f (q x) = r b * x :=
    ConcreteCategory.congr_hom (congrArg (Modules.Hom.app · W) hb) x
  have hgq (x) : g (q x) = r d * x :=
    ConcreteCategory.congr_hom (congrArg (Modules.Hom.app · W) hd) x
  have hs (s) : p (f s) + q (g s) = s :=
    ConcreteCategory.congr_hom (congrArg (Modules.Hom.app · W) h) s
  constructor
  · intro x y hxy
    refine funext fun i => ?_
    rw [Subsingleton.elim i 0]
    exact hr.mul_left_cancel ((hfp _).symm.trans ((congrArg f hxy).trans (hfp _)))
  · intro s
    obtain ⟨x, hx⟩ := hr.dvd (a := g s)
    have h1 : r a * x + r d * x = x := by rw [← add_mul, ← map_add, had, map_one, one_mul]
    have h2 : p (r b * x) = q (r a * x) := by
      rw [← add_left_inj (q (r d * x)), ← map_add q, h1, ← hfq, ← hgq, hs]
    exact ⟨fun _ => f s + r b * x, (map_add p _ _).trans (by rw [h2, ← hx, hs])⟩

/-- **The sheaf of the images is locally free of rank one.** -/
theorem isLocallyFreeOfRank_projectionSheaf {a b c : Γ(X, ⊤)} {E : X.Modules}
    {φ ψ : E ⟶ SheafOfModules.unit X.ringCatSheaf} {u v : SheafOfModules.unit X.ringCatSheaf ⟶ E}
    (h : φ ≫ u + ψ ≫ v = 𝟙 E) (ha : u ≫ φ = Modules.unitMul a) (hc : u ≫ ψ = Modules.unitMul c)
    (hb : v ≫ φ = Modules.unitMul b) (hd : v ≫ ψ = Modules.unitMul (1 - a)) :
    E.IsLocallyFreeOfRank 1 := by
  refine Modules.isLocallyFreeOfRank_of_frames fun x => ?_
  have hx : x ∈ X.basicOpen a ∨ x ∈ X.basicOpen (1 - a) := by
    rw [Scheme.mem_basicOpen_top, Scheme.mem_basicOpen_top]
    refine IsLocalRing.isUnit_or_isUnit_of_add_one ?_
    rw [← map_add, add_sub_cancel, map_one]
  rcases hx with hx | hx
  · exact ⟨_, _, hx, isFrame_app_one h ha hb hd (add_sub_cancel a 1)
      (X.toRingedSpace.isUnit_res_basicOpen a)⟩
  · exact ⟨_, _, hx, isFrame_app_one ((add_comm _ _).trans h) hd hc ha (sub_add_cancel 1 a)
      (X.toRingedSpace.isUnit_res_basicOpen (1 - a))⟩

end ComplementaryLemmas.ChernCharacter
