/-
Translation between the two presentations of Rouquier's 2-Kac–Moody algebra.
-/
import Canon.KacMoody.TwoCategory
import Canon.Other.Proofs.DiagramAlgebra.TwoKacMoody

/-!
# Translation between two presentations of Rouquier's 2-Kac–Moody algebra

`KacMoody.A` is presented on layers that record the weight of the region on their right; the
presentation `Canon.TwoKacMoody.presentation` uses slices that do not. This file gives the
dictionary of letters and generators and the two algebra maps on combinations of diagrams, and
shows that they send diagrams to diagrams. The root datum of the second presentation may live on
another group `Y` of weights, mapped to `X` by a homomorphism `π` that respects roots and coroots.
-/

universe u v v' w w'

noncomputable section

namespace KacMoody.RouquierBridge

open PresentedBicategory
open Canon (GeneralizedCartanMatrix GeneralizedRootDatum SignedIndex TwoPresentation
  GradedTwoQuiver)

section Letters

variable {I : Type u}

/-- The signed index of a letter. -/
def toSigned (l : Letter I) : SignedIndex I := if l.1 = 1 then .pos l.2 else .neg l.2

/-- The letter of a signed index. -/
def toLetter : SignedIndex I → Letter I
  | .pos i => (1, i)
  | .neg i => (-1, i)

/-- The positive letter goes to the positive index. -/
@[simp] theorem toSigned_one (i : I) : toSigned ((1, i) : Letter I) = .pos i := if_pos rfl

/-- The negative letter goes to the negative index. -/
@[simp] theorem toSigned_neg_one (i : I) : toSigned ((-1, i) : Letter I) = .neg i :=
  if_neg (show ¬((-1 : ℤˣ) = 1) by decide)

/-- Every letter is the letter of its signed index. -/
@[simp] theorem toLetter_toSigned (l : Letter I) : toLetter (toSigned l) = l := by
  obtain ⟨e, i⟩ := l
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [toLetter]

/-- Every signed index is the signed index of its letter. -/
@[simp] theorem toSigned_toLetter (s : SignedIndex I) : toSigned (toLetter s) = s := by
  cases s <;> simp [toLetter]

/-- Translating a word to signed indices and back does nothing. -/
@[simp] theorem map_toLetter_map_toSigned (w : List (Letter I)) :
    (w.map toSigned).map toLetter = w := by
  simp [Function.comp_def]

/-- Translating a signed sequence to letters and back does nothing. -/
@[simp] theorem map_toSigned_map_toLetter (w : List (SignedIndex I)) :
    (w.map toLetter).map toSigned = w := by
  simp [Function.comp_def]

end Letters

section Translate

variable {I : Type u} {X : Type v} [AddCommGroup X] {Y : Type v'} [AddCommGroup Y]
  {Γ : Type w'} [AddCommGroup Γ] (k : Type w) [CommRing k]
  {C : GeneralizedCartanMatrix I} (R : GeneralizedRootDatum C Y)
  (deg : Y → Canon.TwoKacMoody.Generator I → Γ)
  (α : I → X) (h : I → X →+ ℤ) (π : Y →+ X)

/-- The generator of the second presentation that corresponds to a generator of `KacMoody.A`. -/
def toGenerator : Gen I X (InvGen h) → Canon.TwoKacMoody.Generator I
  | Sum.inl (i, _) => .dot i
  | Sum.inr (Sum.inl (i, j, _)) => .cross i j
  | Sum.inr (Sum.inr (Sum.inl (i, _))) => .unit i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, _)))) => .counit i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, _))))) => .crossInv i j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(i, _), n⟩))))) => .cupInv i n
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(i, _), n⟩))))) => .capInv i n

/-- The diagram of `KacMoody.A` that corresponds to a generator of the second presentation with
the weight `μ` on its right; an entry of an inverse outside its range goes to zero. -/
def ofGenerator (μ : X) :
    Canon.TwoKacMoody.Generator I → PreCell k (Letter I) (Gen I X (InvGen h))
  | .dot i => FreeAlgebra.ι k ([], Gen.dot i μ, [])
  | .cross i j => FreeAlgebra.ι k ([], Gen.cross i j μ, [])
  | .unit i => FreeAlgebra.ι k ([], Gen.unit i μ, [])
  | .counit i => FreeAlgebra.ι k ([], Gen.counit i μ, [])
  | .crossInv i j => psi k h μ i j
  | .cupInv i m => if hm : m < (h i μ).toNat then phi k h μ i ⟨m, hm⟩ else 0
  | .capInv i m => if hm : m < (-h i μ).toNat then chi k h μ i ⟨m, hm⟩ else 0

/-- The translation of a layer into a slice. -/
def toSlice (l : Layer (Letter I) (Gen I X (InvGen h))) :
    (Canon.TwoKacMoody.quiver R deg).Slice :=
  ⟨l.1.map toSigned, toGenerator h l.2.1, l.2.2.map toSigned⟩

/-- The translation of combinations of layers into combinations of slices. -/
def toOther : PreCell k (Letter I) (Gen I X (InvGen h)) →ₐ[k]
    (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k :=
  FreeAlgebra.lift k fun l => MonoidAlgebra.single (FreeMonoid.of (toSlice R deg h l)) 1

/-- The translation of a slice, seen from the base weight `a`. -/
def ofSlice (a : X) (s : (Canon.TwoKacMoody.quiver R deg).Slice) :
    PreCell k (Letter I) (Gen I X (InvGen h)) :=
  whisk k (s.left.map toLetter) (s.right.map toLetter)
    (ofGenerator k h (wordAct (act α) (s.right.map toLetter) a) s.gen)

/-- The translation of combinations of slices into combinations of layers over the base weight
`a`. -/
def ofOther (a : X) : (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k →ₐ[k]
    PreCell k (Letter I) (Gen I X (InvGen h)) :=
  MonoidAlgebra.lift k _ _ (FreeMonoid.lift (ofSlice k R deg α h a))

/-- The translation of a layer. -/
@[simp] theorem toOther_ι (l : Layer (Letter I) (Gen I X (InvGen h))) :
    toOther k R deg h (FreeAlgebra.ι k l) =
      (Canon.TwoKacMoody.quiver R deg).slice k (l.1.map toSigned) (toGenerator h l.2.1)
        (l.2.2.map toSigned) := by
  simp [toOther, toSlice, GradedTwoQuiver.slice]

/-- The translation of a slice. -/
@[simp] theorem ofOther_slice (a : X) (l : List (SignedIndex I))
    (g : Canon.TwoKacMoody.Generator I) (r : List (SignedIndex I)) :
    ofOther k R deg α h a ((Canon.TwoKacMoody.quiver R deg).slice k l g r) =
      whisk k (l.map toLetter) (r.map toLetter)
        (ofGenerator k h (wordAct (act α) (r.map toLetter) a) g) := by
  simp [ofOther, GradedTwoQuiver.slice, MonoidAlgebra.lift_single, ofSlice]

/-- Translation commutes with writing words on both sides. -/
theorem toOther_whisk (u v : List (Letter I)) (m : PreCell k (Letter I) (Gen I X (InvGen h))) :
    toOther k R deg h (whisk k u v m) =
      (Canon.TwoKacMoody.quiver R deg).whisker k (u.map toSigned) (v.map toSigned)
        (toOther k R deg h m) := by
  have e : (toOther k R deg h).comp (whisk k u v) =
      ((Canon.TwoKacMoody.quiver R deg).whisker k (u.map toSigned) (v.map toSigned)).comp
        (toOther k R deg h) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp [GradedTwoQuiver.slice, GradedTwoQuiver.whisker_single, GradedTwoQuiver.Slice.whisker]
  exact DFunLike.congr_fun e m

/-- The translation back commutes with writing paths on both sides. -/
theorem ofOther_whisker (a : X) (u v : List (SignedIndex I))
    (m : (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k) :
    ofOther k R deg α h a ((Canon.TwoKacMoody.quiver R deg).whisker k u v m) =
      whisk k (u.map toLetter) (v.map toLetter)
        (ofOther k R deg α h (wordAct (act α) (v.map toLetter) a) m) := by
  have e : (ofOther k R deg α h a).comp ((Canon.TwoKacMoody.quiver R deg).whisker k u v) =
      (whisk k (u.map toLetter) (v.map toLetter)).comp
        (ofOther k R deg α h (wordAct (act α) (v.map toLetter) a)) := by
    refine MonoidAlgebra.algHom_ext (fun p => ?_) (Subsingleton.elim _ _)
    induction p using FreeMonoid.recOn with
    | one => simp [← MonoidAlgebra.one_def]
    | of_mul s p ihp =>
      have hs : (MonoidAlgebra.single (FreeMonoid.of s * p) 1 :
          (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k) =
          MonoidAlgebra.single (FreeMonoid.of s) 1 * MonoidAlgebra.single p 1 := by
        simp
      rw [hs, map_mul, map_mul, ihp]
      congr 1
      simp [GradedTwoQuiver.whisker_single, GradedTwoQuiver.Slice.whisker, ofOther, ofSlice,
        MonoidAlgebra.lift_single, whisk_whisk, wordAct_append]
  exact DFunLike.congr_fun e m

section Diagrams

variable {k R deg α h π}

/-- Weights of signed sequences agree with the action of words. -/
theorem wordAct_map_toLetter (hroot : ∀ i, π (R.root i) = α i) (w : List (SignedIndex I))
    (y : Y) :
    wordAct (act α) (w.map toLetter) (π y) =
      π (y + (Canon.TwoKacMoody.quiver R deg).pathWeight w) := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [List.map_cons, wordAct_cons, ih, GradedTwoQuiver.pathWeight_cons]
    cases s <;> simp [toLetter, hroot] <;> abel

/-- The action of a word is the weight of its signed sequence. -/
theorem wordAct_eq (hroot : ∀ i, π (R.root i) = α i) (w : List (Letter I)) (y : Y) :
    wordAct (act α) w (π y) =
      π (y + (Canon.TwoKacMoody.quiver R deg).pathWeight (w.map toSigned)) := by
  rw [← wordAct_map_toLetter hroot, map_toLetter_map_toSigned]

/-- The translation of a generator starts at the translated word. -/
theorem source_toGenerator (g : Gen I X (InvGen h)) :
    (toGenerator h g).source = (Gen.dom (invDom h) g).map toSigned := by
  rcases g with g | g | g | g | g | g | g <;>
    simp [toGenerator, Gen.dom, invDom, Canon.TwoKacMoody.Generator.source]

/-- The translation of a generator ends at the translated word. -/
theorem target_toGenerator (g : Gen I X (InvGen h)) :
    (toGenerator h g).target = (Gen.cod (invCod h) g).map toSigned := by
  rcases g with g | g | g | g | g | g | g <;>
    simp [toGenerator, Gen.cod, invCod, Canon.TwoKacMoody.Generator.target]

/-- The two words of a generator lead to the same weight. -/
theorem wordAct_dom_eq_cod (g : Gen I X (InvGen h)) (μ : X) :
    wordAct (act α) (Gen.dom (invDom h) g) μ = wordAct (act α) (Gen.cod (invCod h) g) μ := by
  rcases g with g | g | g | g | g | g | g <;>
    simp [Gen.dom, Gen.cod, invDom, invCod] <;> abel

/-- A diagram translates to a diagram. -/
theorem toSlice_isDiagram {a : X} {x y : List (Letter I)}
    {d : List (Layer (Letter I) (Gen I X (InvGen h)))}
    (hd : IsDiag (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) a x y d) :
    GradedTwoQuiver.IsDiagram (x.map toSigned) (d.map (toSlice R deg h)) (y.map toSigned) := by
  induction d generalizing x with
  | nil => exact congrArg (List.map toSigned) hd
  | cons l d ih =>
    obtain ⟨-, -, rfl, h4⟩ := hd
    refine ⟨?_, ?_⟩
    · simp [toSlice, GradedTwoQuiver.Slice.source, source_toGenerator]
    · have e : (toSlice R deg h l).target =
          (l.1 ++ Gen.cod (invCod h) l.2.1 ++ l.2.2).map toSigned := by
        simp [toSlice, GradedTwoQuiver.Slice.target, target_toGenerator]
      rw [e]
      exact ih h4

/-- The translation of a product of layers is the single diagram of their slices. -/
theorem toOther_prod (d : List (Layer (Letter I) (Gen I X (InvGen h)))) :
    toOther k R deg h ((d.map (FreeAlgebra.ι k)).prod) =
      MonoidAlgebra.single (FreeMonoid.ofList (d.map (toSlice R deg h))) 1 := by
  induction d with
  | nil => simp [← MonoidAlgebra.one_def]
  | cons l d ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, List.map_cons, FreeMonoid.ofList_cons]
    simp [GradedTwoQuiver.slice, toSlice, MonoidAlgebra.single_mul_single]

/-- Translation sends combinations of diagrams to combinations of diagrams. -/
theorem toOther_mem_diagrams {a : X} {x y : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hm : m ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      a x y) :
    toOther k R deg h m ∈
      (Canon.TwoKacMoody.quiver R deg).diagrams k (x.map toSigned) (y.map toSigned) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [toOther_prod, GradedTwoQuiver.diagrams, MonoidAlgebra.supported_eq_span_single]
    exact Submodule.subset_span ⟨_, by simpa using toSlice_isDiagram hd, rfl⟩
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- The translation of a generator is a combination of diagrams between its words. -/
theorem ofGenerator_mem_cells (g : Canon.TwoKacMoody.Generator I) (μ : X) :
    ofGenerator k h μ g ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) μ (g.source.map toLetter) (g.target.map toLetter) := by
  have hι : ∀ G : Gen I X (InvGen h), Gen.reg (invReg h) G = μ →
      FreeAlgebra.ι k (([] : List (Letter I)), G, ([] : List (Letter I))) ∈
        cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) μ
          (Gen.dom (invDom h) G) (Gen.cod (invCod h) G) := by
    intro G hG
    simpa using prod_mem_cells (k := k) (act := act α) (reg := Gen.reg (invReg h))
      (dom := Gen.dom (invDom h)) (cod := Gen.cod (invCod h)) (a := μ)
      (x := Gen.dom (invDom h) G) (y := Gen.cod (invCod h) G) (d := [([], G, [])])
      ⟨by simpa using hG, wordAct_dom_eq_cod G _, by simp, by simp [isDiag_nil_iff]⟩
  cases g with
  | dot i => exact hι (Gen.dot i μ) rfl
  | cross i j => exact hι (Gen.cross i j μ) rfl
  | unit i => exact hι (Gen.unit i μ) rfl
  | counit i => exact hι (Gen.counit i μ) rfl
  | crossInv i j => exact hι (Gen.extra (Sum.inl (i, j, μ))) rfl
  | cupInv i m =>
    rw [ofGenerator]
    split_ifs with hm
    · exact hι (Gen.extra (Sum.inr (Sum.inl ⟨(i, μ), ⟨m, hm⟩⟩))) rfl
    · exact zero_mem _
  | capInv i m =>
    rw [ofGenerator]
    split_ifs with hm
    · exact hι (Gen.extra (Sum.inr (Sum.inr ⟨(i, μ), ⟨m, hm⟩⟩))) rfl
    · exact zero_mem _

/-- The translation back sends combinations of diagrams to combinations of diagrams. -/
theorem ofOther_mem_cells (a : X) {x y : List (SignedIndex I)}
    {m : (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k}
    (hm : m ∈ (Canon.TwoKacMoody.quiver R deg).diagrams k x y) :
    ofOther k R deg α h a m ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) a (x.map toLetter) (y.map toLetter) := by
  rw [GradedTwoQuiver.diagrams, MonoidAlgebra.supported_eq_span_single] at hm
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨p, hp, rfl⟩ := hm
    induction p using FreeMonoid.recOn generalizing x with
    | one =>
      simp [GradedTwoQuiver.IsDiagram] at hp
      subst hp
      simp [← MonoidAlgebra.one_def, one_mem_cells]
    | of_mul s p ihp =>
      obtain ⟨rfl, h2⟩ : x = s.source ∧ _ := hp
      have e : (MonoidAlgebra.single (FreeMonoid.of s * p) 1 :
          (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k) =
          (Canon.TwoKacMoody.quiver R deg).slice k s.left s.gen s.right *
            MonoidAlgebra.single p 1 := by
        simp [GradedTwoQuiver.slice]
      beta_reduce at ihp ⊢
      rw [e, map_mul, ofOther_slice]
      refine mul_mem_cells ?_ (ihp h2)
      exact Hom₂.whisk_mem_cells_of_eq _ _ rfl
        (by simp [GradedTwoQuiver.Slice.source]) (by simp [GradedTwoQuiver.Slice.target])
        (ofGenerator_mem_cells s.gen _)
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- On combinations of diagrams over `a`, translating there and back does nothing. -/
theorem ofOther_toOther {a : X} {x y : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hm : m ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      a x y) :
    ofOther k R deg α h a (toOther k R deg h m) = m := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil => simp
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, ih hd.2.2.2]
      congr 1
      obtain ⟨u, g, v⟩ := l
      have hreg : Gen.reg (invReg h) g = wordAct (act α) v a := hd.1
      rw [toOther_ι, ofOther_slice, map_toLetter_map_toSigned, map_toLetter_map_toSigned,
        ← hreg]
      rcases g with g | g | g | g | g | ⟨⟨i, μ⟩, n⟩ | ⟨⟨i, μ⟩, n⟩
      case inr.inr.inr.inr.inr.inl =>
        have hn : (n : ℕ) < (h i μ).toNat := n.isLt
        simp [toGenerator, ofGenerator, Gen.reg, invReg, Gen.extra, phi, hn]
      case inr.inr.inr.inr.inr.inr =>
        have hn : (n : ℕ) < (-h i μ).toNat := n.isLt
        simp [toGenerator, ofGenerator, Gen.reg, invReg, Gen.extra, chi, hn]
      all_goals simp [toGenerator, ofGenerator, Gen.reg, invReg, Gen.dot, Gen.cross, Gen.unit,
          Gen.counit, Gen.extra, psi]
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add, map_add, ih, ih']
  | smul c m _ ih => rw [map_smul, map_smul, ih]

end Diagrams

end Translate

end KacMoody.RouquierBridge
