import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.BaseShuffle
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Concat
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.HeadCircles
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.PathColours
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.StageImages

/-!
# Members shuffle circles at every stage

Say that the members of a congruence shuffle the circles when, behind a path of distinct colours
without the plain one, a member automorphism acts as a shuffle of the circles alone. This passes
to the members with one further colour: a path with that colour once has a form with one pair more
at its head and the other colours.

## Main definitions

* `CobordismLow.ShufflesCircles`: members shuffle the circles.

## Main results

* `CobordismLow.ShufflesCircles.insert`: one further colour.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad

universe w v u t k

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {a b : O} {G : List O → List O → Type t}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')} {K K' : Type k}
  {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}
  {rem : ∀ L, G (a :: b :: L) L} {ins : ∀ L, G L (a :: b :: L)}

/-- Behind a path from pairs of distinct colours other than the plain one, the members act on
circles as shuffles. -/
def ShufflesCircles (col : ∀ {L L' : List O}, G L L' → List K) (plain : K)
    (ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L))
    (η : ∀ L, hom (ins L) ≅ coevHead c (nest obj L))
    (P : ∀ {L L' : List O} {p q : Layers G L L'},
      (p.eval obj hom ≅ q.eval obj hom) → Prop) : Prop :=
  ∀ (Q : List Unit) (p : Layers G (pairList a b Q) []), plain ∉ pathColours col p →
    (pathColours col p).Nodup → ∀ (k : ℕ)
      (m : (p.append (headCircles rem ins k)).eval obj hom ≅
        (p.append (headCircles rem ins k)).eval obj hom), P m →
      ∃ σ, IsShuffle (c ≫ e) σ ∧ m = behindIso p (circleEnd ε η k σ)

/-- A cell behind, seen through comparisons of the two parts. -/
theorem behind_conj {B : Type u} [Bicategory.{w, v} B] {x y z : B} {p q : x ⟶ y} {r s : y ⟶ z}
    {pr qs : x ⟶ z} (A : pr ≅ p ≫ r) (Q : qs ≅ q ≫ s) (i : p ≅ q) (j : r ≅ s) (θ : s ≅ s) :
    (A ≪≫ (whiskerRightIso i _ ≪≫ whiskerLeftIso _ j) ≪≫ Q.symm) ≪≫
        (Q ≪≫ whiskerLeftIso q θ ≪≫ Q.symm) ≪≫
        (A ≪≫ (whiskerRightIso i _ ≪≫ whiskerLeftIso _ j) ≪≫ Q.symm).symm =
      A ≪≫ whiskerLeftIso p (j ≪≫ θ ≪≫ j.symm) ≪≫ A.symm := by
  ext
  simp [whisker_exchange_assoc]

/-- The same behind a pair. -/
theorem behind_conj_pair {B : Type u} [Bicategory.{w, v} B] {x x' y z : B} {p : x ⟶ y}
    {P : x ⟶ x'} {q : x' ⟶ y} {r s : y ⟶ z} {pr : x ⟶ z} {qs : x' ⟶ z} (A : pr ≅ p ≫ r)
    (Q : qs ≅ q ≫ s) (i : p ≅ P ≫ q) (j : r ≅ s) (θ : s ≅ s) :
    (A ≪≫ (whiskerRightIso i _ ≪≫ whiskerLeftIso _ j) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso P Q.symm) ≪≫
        whiskerLeftIso P (Q ≪≫ whiskerLeftIso q θ ≪≫ Q.symm) ≪≫
        (A ≪≫ (whiskerRightIso i _ ≪≫ whiskerLeftIso _ j) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso P Q.symm).symm =
      A ≪≫ whiskerLeftIso p (j ≪≫ θ ≪≫ j.symm) ≪≫ A.symm := by
  ext
  simp
  calc
    _ = 𝟙 _ ⊗≫ (i.hom ▷ r ≫ (P ≫ q) ◁ (j.hom ≫ θ.hom ≫ j.inv)) ⊗≫ i.inv ▷ r ⊗≫ A.inv := by
      bicategory
    _ = 𝟙 _ ⊗≫ p ◁ (j.hom ≫ θ.hom ≫ j.inv) ⊗≫ (i.hom ≫ i.inv) ▷ r ⊗≫ A.inv := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

variable {ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L)}
  {η : ∀ L, hom (ins L) ≅ coevHead c (nest obj L)}
  {col : ∀ {L L' : List O}, G L L' → List K} {plain : K}
  {C : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}

/-- Agreement without insertions is membership. -/
theorem Agrees.mem_of_none {d : unit ⟶ tensorObj (obj a) (obj b)} {L L' : List O}
    {q q' : Layers G L L'} {θ : q.eval obj hom ≅ q'.eval obj hom}
    (h : Agrees (a := a) (b := b) d C (.none q) (.none q') θ) : C θ := by
  cases h
  assumption

/-- Agreement behind one insertion is membership behind the pair. -/
theorem Agrees.exists_of_once {d : unit ⟶ tensorObj (obj a) (obj b)} {L L' : List O}
    {q q' : Layers G (a :: b :: L) L'}
    {θ : coevHead d (nest obj L) ≫ q.eval obj hom ≅ coevHead d (nest obj L) ≫ q'.eval obj hom}
    (h : Agrees d C (.once q) (.once q') θ) :
    ∃ m : q.eval obj hom ≅ q'.eval obj hom, C m ∧ θ = whiskerLeftIso _ m := by
  cases h
  exact ⟨_, by assumption, rfl⟩

/-- Members with one further colour shuffle the circles. -/
theorem ShufflesCircles.insert (hC : IsLayerCongruence (obj := obj) (hom := hom) C)
    (h : ShufflesCircles col plain ε η C) (d : unit ⟶ tensorObj (obj a) (obj b)) (ren : K → K')
    (new : K') :
    ShufflesCircles (G := InsertLayer a b G) (hom := InsertLayer.eval hom d)
      (rem := fun L => .old (rem L)) (ins := fun L => .old (ins L))
      (insertColours col ren new) (ren plain) (fun L => ε L) (fun L => η L)
      (fun {_ _ _ _} m => Inserted d C m) := by
  intro Q p hplain hnodup k m hm
  let Φ := oldMap (a := a) (b := b) hom d
  let r := headCircles (G := InsertLayer a b G) (fun L => .old (rem L)) (fun L => .old (ins L)) k
  obtain ⟨ι, hι, hcell⟩ : ∃ ι, IsImage hom d r (headCircles rem ins k) ι ∧
      ι ≪≫ headCirclesIso ε η k = headCirclesIso (hom := InsertLayer.eval hom d)
        (rem := fun L => .old (rem L)) (ins := fun L => .old (ins L))
        (fun L => ε L) (fun L => η L) k := by
    have himg := isImage_path (hom := hom) (d := d) (headCircles rem ins k)
    have hiso := Φ.pathIso_headCircles ε η k
    have key : ∀ {q : Layers (InsertLayer a b G) [] []} (h : Φ.path (headCircles rem ins k) = q)
        (j : q.eval obj (InsertLayer.eval hom d) ≅ endoPow (c ≫ e) k),
        Φ.pathIso (headCircles rem ins k) ≪≫ headCirclesIso ε η k =
          eqToIso (congrArg (Layers.eval obj _) h) ≪≫ j →
        ∃ ι, IsImage hom d q (headCircles rem ins k) ι ∧ ι ≪≫ headCirclesIso ε η k = j := by
      intro q h j hj
      subst h
      exact ⟨_, himg, by simpa using hj⟩
    refine key (Φ.path_headCircles k) _ (hiso.trans (congrArg _ ?_))
    congr 1 <;> funext L <;> exact Iso.refl_trans _
  have hP : Agrees d C (Extracted.append (p.append r) (extract p) (extract r))
      (Extracted.append (p.append r) (extract p) (extract r))
      ((Extracted.appendIso hom d p r (extract p) (extractIso hom d p) (extract r)
          (extractIso hom d r)).symm ≪≫ m ≪≫
        Extracted.appendIso hom d p r (extract p) (extractIso hom d p) (extract r)
          (extractIso hom d r)) :=
    ((((agrees_extract_append hC p r).symm hC).trans hC hm).trans hC
      (agrees_extract_append hC p r)).of_eq (by simp)
  obtain ⟨e₀, he₀⟩ := hι.extract_eq
  revert hP e₀
  have hcol := pathColours_extract col ren new p
  revert hcol
  generalize extractIso hom d p = i, extractIso hom d r = i'
  generalize extract p = E, extract r = E' at i i' ⊢
  intro hcol hP e₀ he₀
  subst e₀
  obtain rfl : i' = ι := Iso.ext (by simpa using he₀)
  suffices hs : ∃ σ, IsShuffle (c ≫ e) σ ∧ m = p.evalAppend obj _ r ≪≫
      whiskerLeftIso _ (i' ≪≫ circleEnd ε η k σ ≪≫ i'.symm) ≪≫
        (p.evalAppend obj _ r).symm by
    obtain ⟨σ, hσ, hmσ⟩ := hs
    refine ⟨σ, hσ, hmσ.trans ?_⟩
    ext
    simp [behindIso, circleEnd, ← hcell, r]
  cases E with
  | none q =>
    simp only at hcol
    rw [hcol] at hplain hnodup
    obtain ⟨σ, hσ, hψ⟩ := h Q q (fun hx => hplain (List.mem_map_of_mem hx))
        (hnodup.of_map ren fun _ _ => mt (congrArg ren)) k _
      hP.mem_of_none
    refine ⟨σ, hσ, ?_⟩
    rw [← behind_conj (p.evalAppend obj _ r) (q.evalAppend obj hom _) i i']
    rw [← show _ = q.evalAppend obj hom _ ≪≫ _ from hψ]
    ext
    simp [Extracted.appendIso]
  | once q =>
    simp only at hcol
    rw [hcol.mem_iff] at hplain
    rw [hcol.nodup_iff] at hnodup
    obtain ⟨ψ₀, hψ₀, hψ⟩ := hP.exists_of_once
    obtain ⟨σ, hσ, hψ'⟩ := h (() :: Q) q
      (fun hx => hplain (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)))
      ((List.nodup_cons.1 hnodup).2.of_map ren fun _ _ => mt (congrArg ren)) k ψ₀ hψ₀
    refine ⟨σ, hσ, ?_⟩
    rw [← behind_conj_pair (p.evalAppend obj _ r) (q.evalAppend obj hom _) i i']
    rw [← show _ = q.evalAppend obj hom _ ≪≫ _ from hψ', ← hψ]
    ext
    simp [Extracted.appendIso]
  | many => exact absurd hnodup hcol

end CobordismLow
