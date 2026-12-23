import Canon.Lemmas.CategoryTheory.Triangulated.DualsOnParts

/-!
# Maps on a part of a category with a frame

Let `q : C ⥤ P` be an exact functor from a triangulated category, and let `b i` be exact functors
on `P` with right adjoints.  Let finitely many fibres of units of the functors `b i` lead from each
`q Y` to an object that the right adjoint of `q` sends to the joint kernel of exact functors `r w`,
`w ∈ l`, on `C`.  Let `Q` be left adjoint to `q` followed by its right adjoint.  Then `Q` sends long
composites of maps in the kernel of the functors `r w` to maps which are zero on the part of `C`
given by `l`, if the functors `b i` kill the images of all such composites of some length.  If maps
from degrees at least zero to low degrees vanish in the values of the functors `b i`, then so do
maps from the values of `Q` on this part.

## Main definitions

* `CategoryTheory.Triangulated.fibresLie`: the objects which lie in a given property after repeated
  fibres.
* `CategoryTheory.Triangulated.ghosts`: composites of maps which finitely many functors send to
  zero.

## Main results

* `CategoryTheory.Triangulated.toPart_map_eq_zero_of_slices`: the ghost lemma.
* `CategoryTheory.Triangulated.exists_forall_toPart_eq_zero_of_slices`: bounded dimension on a part.
-/

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated
open scoped ZeroObject

section Fibres

variable {P : Type*} [Category* P] [Preadditive P] [HasZeroObject P] [HasShift P ℤ]
  [∀ n : ℤ, (shiftFunctor P n).Additive] [Pretriangulated P]
  {κ : Type*} {S : κ → Type*} [∀ i, Category* (S i)]
  {b : ∀ i, P ⥤ S i} {bR : ∀ i, S i ⥤ P}

/-- The objects which lie in `K` after the fibres of the units of the adjunctions of a list. -/
def fibresLie (adj : ∀ i, b i ⊣ bR i) (K : ObjectProperty P) : List κ → ObjectProperty P
  | [] => K
  | i :: L => fun G => ∀ ⦃G' : P⦄ (f : G' ⟶ G) (h : (bR i).obj ((b i).obj G) ⟶ G'⟦(1 : ℤ)⟧),
      Triangle.mk f ((adj i).unit.app G) h ∈ distTriang P → fibresLie adj K L G'

variable [∀ i, Preadditive (S i)] [∀ i, (b i).PreservesZeroMorphisms] (adj : ∀ i, b i ⊣ bR i)

/-- A map which `b i` sends to zero lifts to the fibre of the unit. -/
private theorem exists_lift {i : κ} {Y G : P} {v : Y ⟶ G} (hv : (b i).map v = 0) :
    ∃ (G' : P) (p : G' ⟶ G) (x : _ ⟶ G'⟦(1 : ℤ)⟧) (u : Y ⟶ G'),
      Triangle.mk p ((adj i).unit.app G) x ∈ distTriang P ∧ u ≫ p = v := by
  obtain ⟨G', p, x, hT⟩ := distinguished_cocone_triangle₁ ((adj i).unit.app G)
  have h : v ≫ (adj i).unit.app G = 0 := ((adj i).homEquiv _ _).symm.injective (by
    rw [(adj i).homEquiv_counit, (adj i).homEquiv_counit, Functor.map_comp, hv]
    simp)
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hT v h
  exact ⟨G', p, x, u, hT, hu.symm⟩

variable [∀ i, HasZeroObject (S i)] [∀ i, HasShift (S i) ℤ]
  [∀ i (n : ℤ), (shiftFunctor (S i) n).Additive] [∀ i, Pretriangulated (S i)]
  [∀ i, (b i).CommShift ℤ] [∀ i, (b i).IsTriangulated] {τ : ∀ i, TStructure (S i)} {a : ℕ}
  (ha : ∀ (i j : κ) (n : ℤ) (X : S i), (τ i).le n X →
    (τ j).le (n + a) ((b j).obj ((bR i).obj X)))
  {d : ℤ} (hd : ∀ (i : κ) (X Y : S i), (τ i).ge 0 X → (τ i).le (-d) Y → ∀ f : X ⟶ Y, f = 0)

include ha hd in
/-- Maps between distant degrees lift through repeated fibres. -/
private theorem exists_comp_of_le {K : ObjectProperty P} (L : List κ) {G : P}
    (hG : fibresLie adj K L G) {c : ℤ} (hc : c + L.length * (a + 1) ≤ -d)
    (hGc : ∀ i, (τ i).le c ((b i).obj G)) {Y : P} (hY : ∀ i, (τ i).ge 0 ((b i).obj Y))
    (v : Y ⟶ G) : ∃ (G' : P) (u : Y ⟶ G') (p : G' ⟶ G), K G' ∧ u ≫ p = v := by
  induction L generalizing G c with
  | nil => exact ⟨G, v, 𝟙 G, hG, comp_id _⟩
  | cons i L ih =>
    rw [List.length_cons] at hc
    push_cast at hc
    obtain ⟨G₁, p₁, x, v₁, hT, hv₁⟩ := exists_lift adj (v := v)
      (hd i _ _ (hY i) ((τ i).le_monotone (by nlinarith) _ (hGc i)) _)
    have h1 (j : κ) : (τ j).le (c + a + 1) ((b j).obj G₁) :=
      ((τ j).isLE₂ _ (inv_rot_of_distTriang _ ((b j).map_distinguished _ hT)) _
        ⟨(τ j).le_shift _ _ _ (by ring) _ (ha i j _ _ (hGc i))⟩
          ⟨(τ j).le_monotone (by lia) _ (hGc j)⟩).le
    obtain ⟨G', u, p, hG', hu⟩ := ih (hG p₁ x hT) (by linarith) h1 v₁
    exact ⟨G', u, p ≫ p₁, hG', by rw [reassoc_of% hu, hv₁]⟩

end Fibres

variable {C : Type*} [Category* C] {W : Type*} {D : W → Type*} [∀ w, Category* (D w)]
  [∀ w, Preadditive (D w)]

/-- The composites of a map and `n` maps which the functors `r w`, `w ∈ l`, send to zero. -/
def ghosts (r : ∀ w, C ⥤ D w) (l : Finset W) : ℕ → MorphismProperty C
  | 0 => ⊤
  | n + 1 => fun X Z f => ∃ (Y : C) (g : X ⟶ Y) (h : Y ⟶ Z),
      ghosts r l n g ∧ (∀ w ∈ l, (r w).map h = 0) ∧ g ≫ h = f

variable {r : ∀ w, C ⥤ D w} {l : Finset W}

/-- Long composites of maps which the functors send to zero are composites of shorter ones. -/
private theorem exists_ghosts_add {n m : ℕ} {X Z : C} {f : X ⟶ Z} (hf : ghosts r l (n + m) f) :
    ∃ (Y : C) (g : X ⟶ Y) (h : Y ⟶ Z), ghosts r l n g ∧ ghosts r l m h ∧ g ≫ h = f := by
  induction m generalizing Z with
  | zero => exact ⟨Z, f, 𝟙 Z, hf, trivial, comp_id f⟩
  | succ m ih =>
    obtain ⟨Y, g, h, hg, hh, rfl⟩ := hf
    obtain ⟨Y', g', h', hg', hh', rfl⟩ := ih hg
    exact ⟨Y', g', h' ≫ h, hg', ⟨Y, h', h, hh', hh, rfl⟩, (assoc g' h' h).symm⟩

variable {P : Type*} [Category* P] [Preadditive P] [HasZeroObject P] [HasShift P ℤ]
  [∀ n : ℤ, (shiftFunctor P n).Additive] [Pretriangulated P] {κ : Type*} {S : κ → Type*}
  [∀ i, Category* (S i)] [∀ i, Preadditive (S i)] {b : ∀ i, P ⥤ S i} {bR : ∀ i, S i ⥤ P}
  (adj' : ∀ i, b i ⊣ bR i) {q : C ⥤ P}

/-- Composites of maps which the functors send to zero lift through repeated fibres. -/
private theorem exists_comp_of_ghosts [∀ i, (b i).PreservesZeroMorphisms] {m : ℕ}
    (hm : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ghosts r l m f → ∀ i, (b i).map (q.map f) = 0)
    {K : ObjectProperty P} (L : List κ) {G : P} (hG : fibresLie adj' K L G) {X Y : C} {f : X ⟶ Y}
    (hf : ghosts r l (L.length * m) f) (v : q.obj Y ⟶ G) :
    ∃ (G' : P) (u : q.obj X ⟶ G') (p : G' ⟶ G), K G' ∧ u ≫ p = q.map f ≫ v := by
  induction L generalizing G X Y with
  | nil => exact ⟨G, _, 𝟙 G, hG, comp_id _⟩
  | cons i L ih =>
    rw [List.length_cons, add_one_mul] at hf
    obtain ⟨Z, g, h, hg, hh, rfl⟩ := exists_ghosts_add hf
    obtain ⟨G₁, p₁, x, v₁, hT, hv₁⟩ := exists_lift adj' (i := i) (v := q.map h ≫ v)
      (by rw [Functor.map_comp, hm h hh i, zero_comp])
    obtain ⟨G', u, p, hG', hu⟩ := ih (hG p₁ x hT) hg v₁
    exact ⟨G', u, p ≫ p₁, hG', by rw [reassoc_of% hu, hv₁, Functor.map_comp, assoc]⟩

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] [∀ w, HasZeroObject (D w)] [∀ w, HasShift (D w) ℤ]
  [∀ w (n : ℤ), (shiftFunctor (D w) n).Additive] [∀ w, Pretriangulated (D w)]
  [∀ w, (r w).CommShift ℤ] [∀ w, (r w).IsTriangulated]

/-- Objects which the functors send to zero are zero on the part. -/
theorem isZero_toPart_obj {Z : C} (hZ : jointKernel r l Z) : IsZero ((toPart r l).obj Z) := by
  let f : Z ⟶ 0 := 0
  have : IsIso ((toPart r l).map f) := Localization.inverts _ (jointKernel r l).trW _
    (((jointKernel r l).trW_iff_of_distinguished _
      (rot_of_distTriang _ (contractible_distinguished Z))).2 ((jointKernel r l).le_shift 1 _ hZ))
  exact ((toPart r l).map_isZero (isZero_zero C)).of_iso (asIso ((toPart r l).map f))

variable {qR : P ⥤ C} (adj : q ⊣ qR) {Q : C ⥤ C} (adjQ : Q ⊣ q ⋙ qR)
  (hQ : ∀ Z, jointKernel r l Z → jointKernel r l (Q.obj Z))

include hQ in
omit [Preadditive P] [HasZeroObject P] [HasShift P ℤ] [∀ n : ℤ, (shiftFunctor P n).Additive]
  [Pretriangulated P] in
/-- Maps which factor through an object in the joint kernel are zero on the part. -/
private theorem toPart_map_eq_zero_of_comp {N F : C} (g : Q.obj N ⟶ F) {G : P}
    (hG : jointKernel r l (qR.obj G)) (u : q.obj N ⟶ G) (p : G ⟶ q.obj F)
    (h : adj.homEquiv _ _ (u ≫ p) = adjQ.homEquiv _ _ g) : (toPart r l).map g = 0 := by
  have h1 : g = Q.map (adj.homEquiv _ _ u) ≫ Q.map (qR.map p) ≫ adjQ.counit.app F := by
    rw [← Functor.map_comp_assoc, ← adj.homEquiv_naturality_right, h]
    exact ((adjQ.homEquiv _ _).symm_apply_apply g).symm.trans (adjQ.homEquiv_counit _ _ _)
  rw [h1, Functor.map_comp, (isZero_toPart_obj (hQ _ hG)).eq_of_tgt ((toPart r l).map (Q.map _)) 0,
    zero_comp]

variable [∀ i, HasZeroObject (S i)] [∀ i, HasShift (S i) ℤ]
  [∀ i (n : ℤ), (shiftFunctor (S i) n).Additive] [∀ i, Pretriangulated (S i)]
  [∀ i, (b i).CommShift ℤ] [∀ i, (b i).IsTriangulated] {L : List κ}
  (hL : ∀ Y, fibresLie adj' ((jointKernel r l).inverseImage qR) L (q.obj Y))
include adj adj' adjQ hQ hL

/-- **The ghost lemma.**  Let composites of `m` maps which the functors `r w` send to zero become
zero under `q ⋙ b i`.  Then longer composites become zero under `Q` on the part given by `l`. -/
theorem toPart_map_eq_zero_of_slices {m : ℕ}
    (hm : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ghosts r l m f → ∀ i, (b i).map (q.map f) = 0) {X Y : C}
    {f : X ⟶ Y} (hf : ghosts r l (L.length * m) f) : (toPart r l).map (Q.map f) = 0 := by
  obtain ⟨G, u, p, hG, hu⟩ := exists_comp_of_ghosts adj' hm L (hL (Q.obj Y)) hf
    ((adj.homEquiv _ _).symm (adjQ.unit.app Y))
  refine toPart_map_eq_zero_of_comp adj adjQ hQ (Q.map f) hG u p ?_
  rw [hu, adj.homEquiv_naturality_left, Equiv.apply_symm_apply, adjQ.homEquiv_unit]
  exact adjQ.unit.naturality f

/-- **Bounded dimension on a part.** Let the functors `q ⋙ b i` kill the joint kernel and respect
degrees, and let `b j` after the right adjoint of `b i` raise degrees by at most `a`.  If maps from
degrees at least zero to degrees at most `-d` vanish in the values of `b i`, then on the part given
by `l` maps from `Q N` to far translates of `F` vanish, for `N` in degrees at least zero and `F` in
degrees at most zero. -/
theorem exists_forall_toPart_eq_zero_of_slices [q.CommShift ℤ] [q.IsTriangulated]
    (hb : ∀ Z, jointKernel r l Z → ∀ i, IsZero ((b i).obj (q.obj Z)))
    {s : TStructure C} {σ : ∀ i, TStructure (S i)}
    (hle : ∀ i n X, s.le n X → (σ i).le n ((b i).obj (q.obj X)))
    (hge : ∀ i n X, s.ge n X → (σ i).ge n ((b i).obj (q.obj X))) {a : ℕ}
    (ha : ∀ (i j : κ) (n : ℤ) (X : S i), (σ i).le n X →
      (σ j).le (n + a) ((b j).obj ((bR i).obj X)))
    {d : ℤ} (hd : ∀ (i : κ) (X Y : S i), (σ i).ge 0 X → (σ i).le (-d) Y → ∀ f : X ⟶ Y, f = 0) :
    ∃ m : ℤ, ∀ N F, s.ge 0 N → s.le 0 F → ∀ j ≥ m,
      ∀ u : (toPart r l).obj (Q.obj N) ⟶ (toPart r l).obj (F⟦j⟧), u = 0 := by
  refine ⟨d + L.length * (a + 1), fun N F hN hF j hj u => ?_⟩
  obtain ⟨φ, rfl⟩ := Localization.exists_leftFraction (toPart r l) (jointKernel r l).trW u
  have h1 (i : κ) : (σ i).le (-j) ((b i).obj (q.obj φ.Y')) := by
    obtain ⟨Z, g, h, hT, hZ⟩ := (ObjectProperty.trW_iff _ _).1 φ.hs
    have : IsIso ((b i).map (q.map φ.s)) := (Triangle.isZero₃_iff_isIso₁ _
      ((b i).map_distinguished _ (q.map_distinguished _ hT))).1 (hb Z hZ i)
    exact ((σ i).le (-j)).prop_of_iso (asIso ((b i).map (q.map φ.s)))
      (hle i _ _ (s.le_shift 0 j (-j) (by lia) _ hF))
  obtain ⟨G, v, p, hG, hv⟩ := exists_comp_of_le adj' ha hd L (hL φ.Y') (by lia) h1
    (fun i => hge i _ _ hN) ((adj.homEquiv _ _).symm (adjQ.homEquiv _ _ φ.f))
  rw [MorphismProperty.LeftFraction.map, toPart_map_eq_zero_of_comp adj adjQ hQ φ.f hG v p
    (by rw [hv, Equiv.apply_symm_apply]), zero_comp]

end CategoryTheory.Triangulated
