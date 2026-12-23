import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaAssoc

/-!
# Associativity of the tensor product of arrows of totals

Both nestings of three families map to the lift of the triple of totals, compatibly with the
identification of the concatenations, so the tensor product of arrows of totals is associative.

## Main results

* `HigherCat.GammaFibred.Fam.append_assoc`, `HigherCat.GammaFibred.Fam.tenHom_assoc`
-/

universe u

open CategoryTheory

namespace HigherCat.GammaFibred

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P)

namespace Fam

variable {n : K}

/-- A tensor product seen through a nesting of blocks. -/
theorem tenHom_comp_of_nesting {A B A' B' T T' : Fam P n} {fA : A.total hP ⟶ A'.total hP}
    {fB : B.total hP ⟶ B'.total hP} {t : (A.append B).lift hP ⟶ T.lift hP}
    {t' : (A'.append B').lift hP ⟶ T'.lift hP} {w : T.lift hP ⟶ T'.lift hP}
    {τ : T.lift hP ⟶ (pair (A.total hP) (B.total hP)).lift hP}
    {τ' : T'.lift hP ⟶ (pair (A'.total hP) (B'.total hP)).lift hP}
    (ht : IsFull hP t (𝟙 n)) (ht' : IsFull hP t' (𝟙 n)) (hw : IsFull hP w (𝟙 n))
    (hτ : IsFull hP τ (𝟙 n)) (hτ' : IsFull hP τ' (𝟙 n)) (hc : IsCocart τ')
    (e : t ≫ τ = mergeArr hP A B) (e' : t' ≫ τ' = mergeArr hP A' B')
    (ew : w ≫ τ' = τ ≫ pairArr hP (vert fA) (vert fB) (vert_base fA) (vert_base fB)) :
    tenHom hP fA fB ≫ totalHom hP ht' = totalHom hP ht ≫ totalHom hP hw := by
  have : IsIso (totalHom hP hτ') := isIso_totalHom hP hτ' hc
  have k : ∀ {X Y : Fam P n} {h : X.lift hP ⟶ Y.lift hP},
      IsFull hP h (𝟙 n ≫ 𝟙 n) → IsFull hP h (𝟙 n) := fun h => ⟨h.1, h.2.trans (Category.comp_id _)⟩
  let hp := isFull_pairArr hP (vert fA) (vert fB) (vert_base fA) (vert_base fB)
  rw [← cancel_mono (totalHom hP hτ'), Category.assoc, Category.assoc,
    totalHom_comp hP ht' hτ' (isFull_mergeArr hP A' B') e',
    totalHom_comp hP hw hτ' (k (hw.comp hP hτ')) rfl, ← mergeHom, tenHom_mergeHom, mergeHom,
    ← totalHom_comp hP ht hτ (isFull_mergeArr hP A B) e, Category.assoc, pairHom,
    totalHom_comp hP hτ hp (k (hw.comp hP hτ')) ew.symm]

/-- The family of three objects. -/
abbrev triple (x y z : P.obj (((1 : ℕ) : SegalGamma), n)) : Fam P n :=
  ⟨3, Fin.cases x (Fin.cases y (Fin.cases z fun i => i.elim0))⟩

/-- The arrow to the total of a concatenation after the comparison with the pair. -/
theorem toTotal_mergeHom (X Y : Fam P n) :
    (X.append Y).toTotal hP ≫ vert (mergeHom hP X Y) =
      mergeArr hP X Y ≫ (pair (X.total hP) (Y.total hP)).toTotal hP := by
  rw [mergeHom, vert_totalHom, toTotal_onTotal]

/-- The arrow of totals of pairs after the arrow to the total. -/
theorem pairArr_toTotal {x y x' y' : P.obj (((1 : ℕ) : SegalGamma), n)} (f : x ⟶ x')
    (g : y ⟶ y') :
    pairArr hP (vert f) (vert g) (vert_base f) (vert_base g) ≫ (pair x' y').toTotal hP =
      (pair x y).toTotal hP ≫ vert (pairHom hP f g) := by
  rw [pairHom, vert_totalHom, toTotal_onTotal]

section TripleArr

variable {x y z x' y' z' : P.obj (((1 : ℕ) : SegalGamma), n)} (f : x ⟶ x') (g : y ⟶ y')
  (h : z ⟶ z')

/-- The three arrows between the entries of two triples. -/
def tripleEntry : ∀ a : Fin 3, pt P 1 n ((triple x y z).obj a) ⟶ pt P 1 n
    ((triple x' y' z').obj a) :=
  Fin.cases (vert f) (Fin.cases (vert g) (Fin.cases (vert h) fun i => i.elim0))

/-- The arrow of lifts of triples of three arrows. -/
noncomputable def tripleArr : (triple x y z).lift hP ⟶ (triple x' y' z').lift hP :=
  entrywise hP (x := (triple x y z).obj) (y := (triple x' y' z').obj) (tripleEntry f g h)
    (Fin.cases (vert_base f) (Fin.cases (vert_base g) (Fin.cases (vert_base h) fun i => i.elim0)))

/-- The entries of an arrow of triples. -/
@[reassoc]
theorem tripleArr_proj (a : Fin 3) :
    tripleArr hP f g h ≫ (triple x' y' z').proj hP a =
      (triple x y z).proj hP a ≫ tripleEntry f g h a :=
  entrywise_proj hP (x := (triple x y z).obj) (y := (triple x' y' z').obj) _ _ a

/-- An arrow of triples is full. -/
theorem isFull_tripleArr : IsFull hP (tripleArr hP f g h) (𝟙 n) :=
  isFull_entrywise hP (x := (triple x y z).obj) (y := (triple x' y' z').obj) _ _

end TripleArr

section Left

/-- The first two objects of a triple. -/
noncomputable def firstTwo (x y z : P.obj (((1 : ℕ) : SegalGamma), n)) :
    (triple x y z).lift hP ⟶ (pair x y).lift hP :=
  toLift hP (X := pair x y) (hom₂ SegalGamma.firstTwo (𝟙 n))
    (Fin.cases ((triple x y z).proj hP 0)
      (Fin.cases ((triple x y z).proj hP 1) fun i => i.elim0))
    (Fin.cases ((proj_base hP _ _).trans
        (Prod.ext SegalGamma.nest_comp.1.2.2.2.1.symm (Category.comp_id _).symm))
      (Fin.cases ((proj_base hP _ _).trans
          (Prod.ext SegalGamma.nest_comp.1.2.2.2.2.symm (Category.comp_id _).symm))
        fun i => i.elim0))

/-- The entries of these. -/
@[reassoc]
theorem firstTwo_proj (x y z : P.obj (((1 : ℕ) : SegalGamma), n)) (a : Fin 2) :
    firstTwo hP x y z ≫ (pair x y).proj hP a =
      Fin.cases (motive := fun a => (triple x y z).lift hP ⟶ pt P 1 n ((pair x y).obj a))
        ((triple x y z).proj hP 0)
        (Fin.cases ((triple x y z).proj hP 1) fun i => i.elim0) a :=
  toLift_proj hP (X := pair x y) _ _ _ a

/-- The base of these. -/
theorem firstTwo_base (x y z : P.obj (((1 : ℕ) : SegalGamma), n)) :
    (firstTwo hP x y z).base = hom₂ SegalGamma.firstTwo (𝟙 n) :=
  toLift_base hP (X := pair x y) _ _ _

/-- These are cocartesian. -/
theorem isCocart_firstTwo (x y z : P.obj (((1 : ℕ) : SegalGamma), n)) :
    IsCocart (firstTwo hP x y z) :=
  isCocart_of_proj hP (X := pair x y) fun a => by
    rw [firstTwo_proj]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact isCocart_proj hP _ _
    · exact isCocart_proj hP _ _

variable (X Y W : Fam P n)

/-- The entries of the arrow to the triple of totals. -/
noncomputable def leftEntry : ∀ a : Fin 3,
    ((X.append Y).append W).lift hP ⟶ pt P 1 n ((triple (X.total hP) (Y.total hP)
        (W.total hP)).obj a) :=
  Fin.cases (leftArr hP (X.append Y) W ≫ leftArr hP X Y ≫ X.toTotal hP) (Fin.cases (leftArr hP
      (X.append Y) W ≫ rightArr hP X Y ≫ Y.toTotal hP) (Fin.cases (rightArr hP (X.append Y) W ≫
      W.toTotal hP) fun i => i.elim0))

/-- The bases of these entries. -/
theorem leftEntry_base : ∀ a : Fin 3, (leftEntry hP X Y W a).base =
    hom₂ (SegalGamma.mergeLeft X.len Y.len W.len) (𝟙 n) ≫
      hom₂ (SegalGamma.segalMorphism 3 a) (𝟙 n) :=
  Fin.cases ((congrArg₂ CategoryStruct.comp (leftArr_base hP _ W) (congrArg₂ CategoryStruct.comp
      (leftArr_base hP X Y) (toTotal_base hP X))).trans (Prod.ext
          (SegalGamma.mergeLeft_segal X.len Y.len W.len).1 (Category.id_comp _))) (Fin.cases
          ((congrArg₂ CategoryStruct.comp (leftArr_base hP _ W) (congrArg₂ CategoryStruct.comp
      (rightArr_base hP X Y) (toTotal_base hP Y))).trans (Prod.ext
          (SegalGamma.mergeLeft_segal X.len Y.len W.len).2.1 (Category.id_comp _))) (Fin.cases
          ((congrArg₂ CategoryStruct.comp (rightArr_base hP _ W) (toTotal_base hP W)).trans
      (Prod.ext (SegalGamma.mergeLeft_segal X.len Y.len W.len).2.2 rfl)) fun i => i.elim0))

/-- The arrow of a nested concatenation to the triple of totals. -/
noncomputable def tripleLeft :
    ((X.append Y).append W).lift hP ⟶ (triple (X.total hP) (Y.total hP) (W.total hP)).lift hP :=
  toLift hP (X := triple (X.total hP) (Y.total hP) (W.total hP))
    (hom₂ (SegalGamma.mergeLeft X.len Y.len W.len) (𝟙 n)) (leftEntry hP X Y W)
    (leftEntry_base hP X Y W)

/-- The entries of this arrow. -/
@[reassoc]
theorem tripleLeft_proj (a : Fin 3) :
    tripleLeft hP X Y W ≫ (triple (X.total hP) (Y.total hP) (W.total hP)).proj hP a =
      leftEntry hP X Y W a :=
  toLift_proj hP (X := triple (X.total hP) (Y.total hP) (W.total hP)) _ _ _ a

/-- The base of this arrow. -/
theorem tripleLeft_base :
    (tripleLeft hP X Y W).base = hom₂ (SegalGamma.mergeLeft X.len Y.len W.len) (𝟙 n) :=
  toLift_base hP (X := triple (X.total hP) (Y.total hP) (W.total hP)) _ _ _

/-- This arrow is full. -/
theorem isFull_tripleLeft : IsFull hP (tripleLeft hP X Y W) (𝟙 n) := by
  refine ⟨(congrArg (fun b => CategoryStruct.comp b (SegalGamma.foldMorphism 3))
    (congrArg Prod.fst (tripleLeft_base hP X Y W))).trans ?_,
    congrArg Prod.snd (tripleLeft_base hP X Y W)⟩
  exact (congrArg (CategoryStruct.comp (SegalGamma.mergeLeft X.len Y.len W.len))
    SegalGamma.nest_comp.1.2.2.1.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun b => CategoryStruct.comp b (SegalGamma.foldMorphism 2))
        (SegalGamma.mergeLeft_comp X.len Y.len W.len).1).trans
          (SegalGamma.merge_comp_foldMorphism _ _)))

/-- The entries of the nesting of a triple of totals. -/
noncomputable def nestLeftEntry : ∀ a : Fin 2,
    (triple (X.total hP) (Y.total hP) (W.total hP)).lift hP ⟶ pt P 1 n ((pair
        ((X.append Y).total hP) (W.total hP)).obj a) :=
  Fin.cases (firstTwo hP (X.total hP) (Y.total hP) (W.total hP) ≫
      (pair (X.total hP) (Y.total hP)).toTotal hP ≫ vert (inv (mergeHom hP X Y) :)) (Fin.cases
          ((triple (X.total hP) (Y.total hP) (W.total hP)).proj hP 2) fun i => i.elim0)

/-- The bases of these entries. -/
theorem nestLeftEntry_base : ∀ a : Fin 2, (nestLeftEntry hP X Y W a).base =
    hom₂ SegalGamma.nestLeft (𝟙 n) ≫ hom₂ (SegalGamma.segalMorphism 2 a) (𝟙 n) :=
  Fin.cases ((congrArg₂ CategoryStruct.comp (firstTwo_base hP _ _ _) (congrArg₂ CategoryStruct.comp
      (toTotal_base hP _) (vert_base (inv (mergeHom hP X Y))))).trans (Prod.ext
        ((congrArg (CategoryStruct.comp SegalGamma.firstTwo) (Category.comp_id _)).trans
          SegalGamma.nest_comp.1.1.symm) (Category.id_comp _))) (Fin.cases ((proj_base hP _ _).trans
              (Prod.ext SegalGamma.nest_comp.1.2.1.symm
      (Category.comp_id _).symm)) fun i => i.elim0)

/-- The nesting of a triple of totals. -/
noncomputable def nestLeftArr :
    (triple (X.total hP) (Y.total hP) (W.total hP)).lift hP ⟶ (pair ((X.append Y).total hP)
        (W.total hP)).lift hP :=
  toLift hP (X := (pair ((X.append Y).total hP) (W.total hP))) (hom₂ SegalGamma.nestLeft (𝟙 n))
      (nestLeftEntry hP X Y W)
    (nestLeftEntry_base hP X Y W)

/-- The entries of the nesting. -/
@[reassoc]
theorem nestLeftArr_proj (a : Fin 2) : nestLeftArr hP X Y W ≫ (pair ((X.append Y).total hP)
    (W.total hP)).proj hP a = nestLeftEntry hP X Y W a :=
  toLift_proj hP (X := (pair ((X.append Y).total hP) (W.total hP))) _ _ _ a

/-- The base of the nesting. -/
theorem nestLeftArr_base : (nestLeftArr hP X Y W).base = hom₂ SegalGamma.nestLeft (𝟙 n) :=
  toLift_base hP (X := (pair ((X.append Y).total hP) (W.total hP))) _ _ _

/-- The nesting is full. -/
theorem isFull_nestLeftArr : IsFull hP (nestLeftArr hP X Y W) (𝟙 n) :=
  ⟨(congrArg (fun b => CategoryStruct.comp b (SegalGamma.foldMorphism 2))
    (congrArg Prod.fst (nestLeftArr_base hP X Y W))).trans SegalGamma.nest_comp.1.2.2.1,
    congrArg Prod.snd (nestLeftArr_base hP X Y W)⟩

/-- The nesting is cocartesian. -/
theorem isCocart_nestLeftArr : IsCocart (nestLeftArr hP X Y W) :=
  isCocart_of_proj hP (X := (pair ((X.append Y).total hP) (W.total hP))) fun a => by
    rw [nestLeftArr_proj]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact (isCocart_firstTwo hP _ _ _).comp ((isCocart_toTotal hP _).comp
        ((isCocart_vert_iff (inv (mergeHom hP X Y))).2 IsIso.inv_isIso))
    · exact isCocart_proj hP _ _

/-- The two outer blocks through the triple of totals. -/
theorem tripleLeft_firstTwo :
    tripleLeft hP X Y W ≫ firstTwo hP (X.total hP) (Y.total hP) (W.total hP) = leftArr hP
        (X.append Y) W ≫ mergeArr hP X Y := by
  refine hom_ext_entries hP (X := pair (X.total hP) (Y.total hP)) ?_ fun a => ?_
  · exact (comp_base_snd (congrArg Prod.snd (tripleLeft_base hP X Y W))
      (congrArg Prod.snd (firstTwo_base hP _ _ _))).trans (comp_base_snd
        (congrArg Prod.snd (leftArr_base hP _ W)) (isFull_mergeArr hP _ _).2).symm
  · rw [Category.assoc, firstTwo_proj, Category.assoc, mergeArr_proj]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact tripleLeft_proj hP X Y W 0
    · exact tripleLeft_proj hP X Y W 1

/-- The arrow to the triple followed by the nesting is the arrow to the pair of totals. -/
theorem tripleLeft_nestLeftArr :
    tripleLeft hP X Y W ≫ nestLeftArr hP X Y W = mergeArr hP (X.append Y) W := by
  refine hom_ext_entries hP (X := (pair ((X.append Y).total hP) (W.total hP))) ?_ fun a => ?_
  · exact (comp_base_snd (congrArg Prod.snd (tripleLeft_base hP X Y W))
      (congrArg Prod.snd (nestLeftArr_base hP X Y W))).trans (isFull_mergeArr hP _ _).2.symm
  · rw [Category.assoc, nestLeftArr_proj, mergeArr_proj]
    have := isIso_vert (mergeHom hP X Y)
    have key : tripleLeft hP X Y W ≫ firstTwo hP (X.total hP) (Y.total hP) (W.total hP) ≫
        (pair (X.total hP) (Y.total hP)).toTotal hP ≫ vert (inv (mergeHom hP X Y) :) =
          leftArr hP (X.append Y) W ≫ (X.append Y).toTotal hP := by
      rw [reassoc_of% tripleLeft_firstTwo hP X Y W, ← reassoc_of% toTotal_mergeHom hP X Y,
        ← vert_comp, IsIso.hom_inv_id, vert_id, Category.comp_id]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact key
    · exact tripleLeft_proj hP X Y W 2

variable {X Y W} {X' Y' W' : Fam P n} (f : X.total hP ⟶ X'.total hP)
  (g : Y.total hP ⟶ Y'.total hP) (h : W.total hP ⟶ W'.total hP)

/-- Three arrows commute with the nesting. -/
theorem tripleArr_nestLeftArr :
    tripleArr hP f g h ≫ nestLeftArr hP X' Y' W' = nestLeftArr hP X Y W ≫
      pairArr hP (vert (tenHom hP f g)) (vert h) (vert_base (tenHom hP f g)) (vert_base h) := by
  refine hom_ext_entries hP (X := (pair ((X'.append Y').total hP) (W'.total hP))) ?_ fun a => ?_
  · exact (comp_base_snd (isFull_tripleArr hP f g h).2
      (congrArg Prod.snd (nestLeftArr_base hP X' Y' W'))).trans (comp_base_snd
        (congrArg Prod.snd (nestLeftArr_base hP X Y W)) (isFull_pairArr hP _ _ _ _).2).symm
  · rw [Category.assoc, nestLeftArr_proj, Category.assoc, pairArr_proj, nestLeftArr_proj_assoc]
    have e₁ : tripleArr hP f g h ≫ firstTwo hP (X'.total hP) (Y'.total hP) (W'.total hP) =
        firstTwo hP (X.total hP) (Y.total hP) (W.total hP) ≫
          pairArr hP (vert f) (vert g) (vert_base f) (vert_base g) := by
      refine hom_ext_entries hP (X := pair (X'.total hP) (Y'.total hP)) ?_ fun b => ?_
      · exact (comp_base_snd (isFull_tripleArr hP f g h).2
          (congrArg Prod.snd (firstTwo_base hP _ _ _))).trans (comp_base_snd
            (congrArg Prod.snd (firstTwo_base hP _ _ _)) (isFull_pairArr hP _ _ _ _).2).symm
      · rw [Category.assoc, firstTwo_proj, Category.assoc, pairArr_proj, firstTwo_proj_assoc]
        refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) b
        · exact tripleArr_proj hP f g h 0
        · exact tripleArr_proj hP f g h 1
    have key : tripleArr hP f g h ≫ firstTwo hP (X'.total hP) (Y'.total hP) (W'.total hP) ≫
        (pair (X'.total hP) (Y'.total hP)).toTotal hP ≫ vert (inv (mergeHom hP X' Y') :) =
          (firstTwo hP (X.total hP) (Y.total hP) (W.total hP) ≫ (pair (X.total hP)
              (Y.total hP)).toTotal hP ≫
            vert (inv (mergeHom hP X Y) :)) ≫ vert (tenHom hP f g) := by
      rw [reassoc_of% e₁, reassoc_of% pairArr_toTotal hP f g, Category.assoc, Category.assoc,
        ← vert_comp, ← vert_comp, tenHom, IsIso.inv_hom_id_assoc]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact key
    · exact tripleArr_proj hP f g h 2

end Left

section Right

/-- The last two objects of a triple. -/
noncomputable def lastTwo (x y z : P.obj (((1 : ℕ) : SegalGamma), n)) :
    (triple x y z).lift hP ⟶ (pair y z).lift hP :=
  toLift hP (X := pair y z) (hom₂ SegalGamma.lastTwo (𝟙 n))
    (Fin.cases ((triple x y z).proj hP 1)
      (Fin.cases ((triple x y z).proj hP 2) fun i => i.elim0))
    (Fin.cases ((proj_base hP _ _).trans
        (Prod.ext SegalGamma.nest_comp.2.2.2.2.1.symm (Category.comp_id _).symm))
      (Fin.cases ((proj_base hP _ _).trans
          (Prod.ext SegalGamma.nest_comp.2.2.2.2.2.symm (Category.comp_id _).symm))
        fun i => i.elim0))

/-- The entries of these. -/
@[reassoc]
theorem lastTwo_proj (x y z : P.obj (((1 : ℕ) : SegalGamma), n)) (a : Fin 2) :
    lastTwo hP x y z ≫ (pair y z).proj hP a =
      Fin.cases (motive := fun a => (triple x y z).lift hP ⟶ pt P 1 n ((pair y z).obj a))
        ((triple x y z).proj hP 1)
        (Fin.cases ((triple x y z).proj hP 2) fun i => i.elim0) a :=
  toLift_proj hP (X := pair y z) _ _ _ a

/-- The base of these. -/
theorem lastTwo_base (x y z : P.obj (((1 : ℕ) : SegalGamma), n)) :
    (lastTwo hP x y z).base = hom₂ SegalGamma.lastTwo (𝟙 n) :=
  toLift_base hP (X := pair y z) _ _ _

/-- These are cocartesian. -/
theorem isCocart_lastTwo (x y z : P.obj (((1 : ℕ) : SegalGamma), n)) :
    IsCocart (lastTwo hP x y z) :=
  isCocart_of_proj hP (X := pair y z) fun a => by
    rw [lastTwo_proj]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact isCocart_proj hP _ _
    · exact isCocart_proj hP _ _

variable (X Y W : Fam P n)

/-- The entries of the arrow to the triple of totals. -/
noncomputable def rightEntry : ∀ a : Fin 3,
    (X.append (Y.append W)).lift hP ⟶ pt P 1 n ((triple (X.total hP) (Y.total hP)
        (W.total hP)).obj a) :=
  Fin.cases (leftArr hP X (Y.append W) ≫ X.toTotal hP) (Fin.cases (rightArr hP X (Y.append W) ≫
      leftArr hP Y W ≫ Y.toTotal hP) (Fin.cases (rightArr hP X (Y.append W) ≫ rightArr hP Y W ≫
      W.toTotal hP) fun i => i.elim0))

/-- The bases of these entries. -/
theorem rightEntry_base : ∀ a : Fin 3, (rightEntry hP X Y W a).base =
    hom₂ (SegalGamma.mergeRight X.len Y.len W.len) (𝟙 n) ≫
      hom₂ (SegalGamma.segalMorphism 3 a) (𝟙 n) :=
  Fin.cases ((congrArg₂ CategoryStruct.comp (leftArr_base hP X _) (toTotal_base hP X)).trans
      (Prod.ext (SegalGamma.mergeRight_segal X.len Y.len W.len).1 rfl)) (Fin.cases
          ((congrArg₂ CategoryStruct.comp (rightArr_base hP X _) (congrArg₂ CategoryStruct.comp
      (leftArr_base hP Y W) (toTotal_base hP Y))).trans (Prod.ext
          (SegalGamma.mergeRight_segal X.len Y.len W.len).2.1 (Category.id_comp _))) (Fin.cases
          ((congrArg₂ CategoryStruct.comp (rightArr_base hP X _) (congrArg₂ CategoryStruct.comp
      (rightArr_base hP Y W) (toTotal_base hP W))).trans (Prod.ext
          (SegalGamma.mergeRight_segal X.len Y.len W.len).2.2
          (Category.id_comp _))) fun i => i.elim0))

/-- The arrow of a nested concatenation to the triple of totals. -/
noncomputable def tripleRight :
    (X.append (Y.append W)).lift hP ⟶ (triple (X.total hP) (Y.total hP) (W.total hP)).lift hP :=
  toLift hP (X := triple (X.total hP) (Y.total hP) (W.total hP))
    (hom₂ (SegalGamma.mergeRight X.len Y.len W.len) (𝟙 n)) (rightEntry hP X Y W)
    (rightEntry_base hP X Y W)

/-- The entries of this arrow. -/
@[reassoc]
theorem tripleRight_proj (a : Fin 3) :
    tripleRight hP X Y W ≫ (triple (X.total hP) (Y.total hP) (W.total hP)).proj hP a =
      rightEntry hP X Y W a :=
  toLift_proj hP (X := triple (X.total hP) (Y.total hP) (W.total hP)) _ _ _ a

/-- The base of this arrow. -/
theorem tripleRight_base :
    (tripleRight hP X Y W).base = hom₂ (SegalGamma.mergeRight X.len Y.len W.len) (𝟙 n) :=
  toLift_base hP (X := triple (X.total hP) (Y.total hP) (W.total hP)) _ _ _

/-- This arrow is full. -/
theorem isFull_tripleRight : IsFull hP (tripleRight hP X Y W) (𝟙 n) := by
  refine ⟨(congrArg (fun b => CategoryStruct.comp b (SegalGamma.foldMorphism 3))
    (congrArg Prod.fst (tripleRight_base hP X Y W))).trans ?_,
    congrArg Prod.snd (tripleRight_base hP X Y W)⟩
  exact (congrArg (CategoryStruct.comp (SegalGamma.mergeRight X.len Y.len W.len))
    SegalGamma.nest_comp.2.2.2.1.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun b => CategoryStruct.comp b (SegalGamma.foldMorphism 2))
        (SegalGamma.mergeRight_comp X.len Y.len W.len).1).trans
          (SegalGamma.merge_comp_foldMorphism _ _)))

/-- The entries of the nesting of a triple of totals. -/
noncomputable def nestRightEntry : ∀ a : Fin 2,
    (triple (X.total hP) (Y.total hP) (W.total hP)).lift hP ⟶ pt P 1 n ((pair (X.total hP)
        ((Y.append W).total hP)).obj a) :=
  Fin.cases ((triple (X.total hP) (Y.total hP) (W.total hP)).proj hP 0) (Fin.cases (lastTwo hP
      (X.total hP) (Y.total hP) (W.total hP) ≫
      (pair (Y.total hP) (W.total hP)).toTotal hP ≫ vert (inv
          (mergeHom hP Y W) :)) fun i => i.elim0)

/-- The bases of these entries. -/
theorem nestRightEntry_base : ∀ a : Fin 2, (nestRightEntry hP X Y W a).base =
    hom₂ SegalGamma.nestRight (𝟙 n) ≫ hom₂ (SegalGamma.segalMorphism 2 a) (𝟙 n) :=
  Fin.cases ((proj_base hP _ _).trans (Prod.ext SegalGamma.nest_comp.2.1.symm
      (Category.comp_id _).symm)) (Fin.cases ((congrArg₂ CategoryStruct.comp (lastTwo_base hP _ _ _)
          (congrArg₂ CategoryStruct.comp
      (toTotal_base hP _) (vert_base (inv (mergeHom hP Y W))))).trans (Prod.ext
        ((congrArg (CategoryStruct.comp SegalGamma.lastTwo) (Category.comp_id _)).trans
          SegalGamma.nest_comp.2.2.1.symm) (Category.id_comp _))) fun i => i.elim0)

/-- The nesting of a triple of totals. -/
noncomputable def nestRightArr :
    (triple (X.total hP) (Y.total hP) (W.total hP)).lift hP ⟶ (pair (X.total hP)
        ((Y.append W).total hP)).lift hP :=
  toLift hP (X := (pair (X.total hP) ((Y.append W).total hP))) (hom₂ SegalGamma.nestRight (𝟙 n))
      (nestRightEntry hP X Y W)
    (nestRightEntry_base hP X Y W)

/-- The entries of the nesting. -/
@[reassoc]
theorem nestRightArr_proj (a : Fin 2) : nestRightArr hP X Y W ≫ (pair (X.total hP)
    ((Y.append W).total hP)).proj hP a = nestRightEntry hP X Y W a :=
  toLift_proj hP (X := (pair (X.total hP) ((Y.append W).total hP))) _ _ _ a

/-- The base of the nesting. -/
theorem nestRightArr_base : (nestRightArr hP X Y W).base = hom₂ SegalGamma.nestRight (𝟙 n) :=
  toLift_base hP (X := (pair (X.total hP) ((Y.append W).total hP))) _ _ _

/-- The nesting is full. -/
theorem isFull_nestRightArr : IsFull hP (nestRightArr hP X Y W) (𝟙 n) :=
  ⟨(congrArg (fun b => CategoryStruct.comp b (SegalGamma.foldMorphism 2))
    (congrArg Prod.fst (nestRightArr_base hP X Y W))).trans SegalGamma.nest_comp.2.2.2.1,
    congrArg Prod.snd (nestRightArr_base hP X Y W)⟩

/-- The nesting is cocartesian. -/
theorem isCocart_nestRightArr : IsCocart (nestRightArr hP X Y W) :=
  isCocart_of_proj hP (X := (pair (X.total hP) ((Y.append W).total hP))) fun a => by
    rw [nestRightArr_proj]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact isCocart_proj hP _ _
    · exact (isCocart_lastTwo hP _ _ _).comp ((isCocart_toTotal hP _).comp
        ((isCocart_vert_iff (inv (mergeHom hP Y W))).2 IsIso.inv_isIso))

/-- The two outer blocks through the triple of totals. -/
theorem tripleRight_lastTwo :
    tripleRight hP X Y W ≫ lastTwo hP (X.total hP) (Y.total hP) (W.total hP) = rightArr hP X
        (Y.append W) ≫ mergeArr hP Y W := by
  refine hom_ext_entries hP (X := pair (Y.total hP) (W.total hP)) ?_ fun a => ?_
  · exact (comp_base_snd (congrArg Prod.snd (tripleRight_base hP X Y W))
      (congrArg Prod.snd (lastTwo_base hP _ _ _))).trans (comp_base_snd
        (congrArg Prod.snd (rightArr_base hP X _)) (isFull_mergeArr hP _ _).2).symm
  · rw [Category.assoc, lastTwo_proj, Category.assoc, mergeArr_proj]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact tripleRight_proj hP X Y W 1
    · exact tripleRight_proj hP X Y W 2

/-- The arrow to the triple followed by the nesting is the arrow to the pair of totals. -/
theorem tripleRight_nestRightArr :
    tripleRight hP X Y W ≫ nestRightArr hP X Y W = mergeArr hP X (Y.append W) := by
  refine hom_ext_entries hP (X := (pair (X.total hP) ((Y.append W).total hP))) ?_ fun a => ?_
  · exact (comp_base_snd (congrArg Prod.snd (tripleRight_base hP X Y W))
      (congrArg Prod.snd (nestRightArr_base hP X Y W))).trans (isFull_mergeArr hP _ _).2.symm
  · rw [Category.assoc, nestRightArr_proj, mergeArr_proj]
    have := isIso_vert (mergeHom hP Y W)
    have key : tripleRight hP X Y W ≫ lastTwo hP (X.total hP) (Y.total hP) (W.total hP) ≫
        (pair (Y.total hP) (W.total hP)).toTotal hP ≫ vert (inv (mergeHom hP Y W) :) =
          rightArr hP X (Y.append W) ≫ (Y.append W).toTotal hP := by
      rw [reassoc_of% tripleRight_lastTwo hP X Y W, ← reassoc_of% toTotal_mergeHom hP Y W,
        ← vert_comp, IsIso.hom_inv_id, vert_id, Category.comp_id]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact tripleRight_proj hP X Y W 0
    · exact key

variable {X Y W} {X' Y' W' : Fam P n} (f : X.total hP ⟶ X'.total hP)
  (g : Y.total hP ⟶ Y'.total hP) (h : W.total hP ⟶ W'.total hP)

/-- Three arrows commute with the nesting. -/
theorem tripleArr_nestRightArr :
    tripleArr hP f g h ≫ nestRightArr hP X' Y' W' = nestRightArr hP X Y W ≫
      pairArr hP (vert f) (vert (tenHom hP g h)) (vert_base f) (vert_base (tenHom hP g h)) := by
  refine hom_ext_entries hP (X := (pair (X'.total hP) ((Y'.append W').total hP))) ?_ fun a => ?_
  · exact (comp_base_snd (isFull_tripleArr hP f g h).2
      (congrArg Prod.snd (nestRightArr_base hP X' Y' W'))).trans (comp_base_snd
        (congrArg Prod.snd (nestRightArr_base hP X Y W)) (isFull_pairArr hP _ _ _ _).2).symm
  · rw [Category.assoc, nestRightArr_proj, Category.assoc, pairArr_proj, nestRightArr_proj_assoc]
    have e₁ : tripleArr hP f g h ≫ lastTwo hP (X'.total hP) (Y'.total hP) (W'.total hP) =
        lastTwo hP (X.total hP) (Y.total hP) (W.total hP) ≫
          pairArr hP (vert g) (vert h) (vert_base g) (vert_base h) := by
      refine hom_ext_entries hP (X := pair (Y'.total hP) (W'.total hP)) ?_ fun b => ?_
      · exact (comp_base_snd (isFull_tripleArr hP f g h).2
          (congrArg Prod.snd (lastTwo_base hP _ _ _))).trans (comp_base_snd
            (congrArg Prod.snd (lastTwo_base hP _ _ _)) (isFull_pairArr hP _ _ _ _).2).symm
      · rw [Category.assoc, lastTwo_proj, Category.assoc, pairArr_proj, lastTwo_proj_assoc]
        refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) b
        · exact tripleArr_proj hP f g h 1
        · exact tripleArr_proj hP f g h 2
    have key : tripleArr hP f g h ≫ lastTwo hP (X'.total hP) (Y'.total hP) (W'.total hP) ≫
        (pair (Y'.total hP) (W'.total hP)).toTotal hP ≫ vert (inv (mergeHom hP Y' W') :) =
          (lastTwo hP (X.total hP) (Y.total hP) (W.total hP) ≫ (pair (Y.total hP)
              (W.total hP)).toTotal hP ≫
            vert (inv (mergeHom hP Y W) :)) ≫ vert (tenHom hP g h) := by
      rw [reassoc_of% e₁, reassoc_of% pairArr_toTotal hP g h, Category.assoc, Category.assoc,
        ← vert_comp, ← vert_comp, tenHom, IsIso.inv_hom_id_assoc]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact tripleArr_proj hP f g h 0
    · exact key

end Right

/-- Concatenation is associative. -/
theorem append_assoc (X Y W : Fam P n) : (X.append Y).append W = X.append (Y.append W) := by
  refine ext' (Nat.add_assoc _ _ _) fun a => ?_
  exact congrFun (Fin.append_assoc X.obj Y.obj W.obj) a

/-- The tensor product of arrows of totals is associative. -/
theorem tenHom_assoc {X Y W X' Y' W' : Fam P n} (f : X.total hP ⟶ X'.total hP)
    (g : Y.total hP ⟶ Y'.total hP) (h : W.total hP ⟶ W'.total hP) :
    (⟨_, _, tenHom hP (tenHom hP f g) h⟩ : Mor hP n) = ⟨_, _, tenHom hP f (tenHom hP g h)⟩ := by
  have hl := tenHom_comp_of_nesting hP (isFull_tripleLeft hP X Y W)
    (isFull_tripleLeft hP X' Y' W') (isFull_tripleArr hP f g h) (isFull_nestLeftArr hP X Y W)
    (isFull_nestLeftArr hP X' Y' W') (isCocart_nestLeftArr hP X' Y' W')
    (tripleLeft_nestLeftArr hP X Y W) (tripleLeft_nestLeftArr hP X' Y' W')
    (tripleArr_nestLeftArr hP f g h)
  have hr := tenHom_comp_of_nesting hP (isFull_tripleRight hP X Y W)
    (isFull_tripleRight hP X' Y' W') (isFull_tripleArr hP f g h) (isFull_nestRightArr hP X Y W)
    (isFull_nestRightArr hP X' Y' W') (isCocart_nestRightArr hP X' Y' W')
    (tripleRight_nestRightArr hP X Y W) (tripleRight_nestRightArr hP X' Y' W')
    (tripleArr_nestRightArr hP f g h)
  -- the two triples of blocks agree along the identification
  have hc : ∀ A B C : Fam P n,
      eqToHom (congrArg (lift hP) (append_assoc A B C)) ≫ tripleRight hP A B C =
        tripleLeft hP A B C := by
    intro A B C
    have eA : eqToHom (congrArg (lift hP) (append_assoc A B C)) ≫ leftArr hP A (B.append C) =
        leftArr hP (A.append B) C ≫ leftArr hP A B := by
      refine hom_ext_entries hP ((comp_base_snd (eqToHom_base_snd hP (append_assoc A B C))
        (congrArg Prod.snd (leftArr_base hP A _))).trans (comp_base_snd
          (congrArg Prod.snd (leftArr_base hP _ C))
          (congrArg Prod.snd (leftArr_base hP A B))).symm) fun a => ?_
      simp only [Category.assoc]
      rw [leftArr_proj, leftArr_proj, reassoc_of% eqToHom_proj hP (append_assoc A B C),
        reassoc_of% leftArr_proj hP (A.append B) C]
      simp only [eqToHom_trans]
      exact proj_comp_eqToHom_congr hP _ (Fin.ext rfl) _ _
    have eB : eqToHom (congrArg (lift hP) (append_assoc A B C)) ≫ rightArr hP A (B.append C) ≫
        leftArr hP B C = leftArr hP (A.append B) C ≫ rightArr hP A B := by
      refine hom_ext_entries hP ((comp_base_snd (eqToHom_base_snd hP (append_assoc A B C))
        (comp_base_snd (congrArg Prod.snd (rightArr_base hP A _))
          (congrArg Prod.snd (leftArr_base hP B C)))).trans (comp_base_snd
          (congrArg Prod.snd (leftArr_base hP _ C))
          (congrArg Prod.snd (rightArr_base hP A B))).symm) fun a => ?_
      simp only [Category.assoc]
      rw [leftArr_proj, rightArr_proj, reassoc_of% rightArr_proj hP A (B.append C),
        reassoc_of% eqToHom_proj hP (append_assoc A B C),
        reassoc_of% leftArr_proj hP (A.append B) C]
      simp only [eqToHom_trans]
      exact proj_comp_eqToHom_congr hP _ (Fin.ext rfl) _ _
    have eC : eqToHom (congrArg (lift hP) (append_assoc A B C)) ≫ rightArr hP A (B.append C) ≫
        rightArr hP B C = rightArr hP (A.append B) C := by
      refine hom_ext_entries hP ((comp_base_snd (eqToHom_base_snd hP (append_assoc A B C))
        (comp_base_snd (congrArg Prod.snd (rightArr_base hP A _))
          (congrArg Prod.snd (rightArr_base hP B C)))).trans
          (congrArg Prod.snd (rightArr_base hP _ C)).symm) fun a => ?_
      simp only [Category.assoc]
      rw [rightArr_proj, rightArr_proj, reassoc_of% rightArr_proj hP A (B.append C),
        reassoc_of% eqToHom_proj hP (append_assoc A B C)]
      simp only [eqToHom_trans]
      exact proj_comp_eqToHom_congr hP _ (Fin.ext (Nat.add_assoc _ _ _).symm) _ _
    refine hom_ext_entries hP (X := triple (A.total hP) (B.total hP) (C.total hP))
      ((comp_base_snd (eqToHom_base_snd hP (append_assoc A B C))
        (congrArg Prod.snd (tripleRight_base hP A B C))).trans
        (congrArg Prod.snd (tripleLeft_base hP A B C)).symm) fun a => ?_
    rw [Category.assoc, tripleRight_proj, tripleLeft_proj]
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)) a
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.toTotal hP) eA).trans
        (Category.assoc _ _ _))
    · exact (reassoc_of% eB) (B.toTotal hP)
    · exact (reassoc_of% eC) (C.toTotal hP)
  have full := isFull_eqToHom hP (append_assoc X Y W)
  have full' := isFull_eqToHom hP (append_assoc X' Y' W')
  have sq : IsSquare hP full full' (tenHom hP (tenHom hP f g) h) (tenHom hP f (tenHom hP g h)) := by
    have : IsIso (totalHom hP (isFull_tripleRight hP X' Y' W')) := by
      have : IsIso (totalHom hP (isFull_tripleRight hP X' Y' W') ≫
          totalHom hP (isFull_nestRightArr hP X' Y' W')) := by
        rw [totalHom_comp hP _ _ (isFull_mergeArr hP _ _) (tripleRight_nestRightArr hP X' Y' W')]
        exact inferInstanceAs (IsIso (mergeHom hP _ _))
      have := isIso_totalHom hP (isFull_nestRightArr hP X' Y' W')
        (isCocart_nestRightArr hP X' Y' W')
      exact IsIso.of_isIso_comp_right _ (totalHom hP (isFull_nestRightArr hP X' Y' W'))
    rw [IsSquare, ← vert_totalHom, ← vert_totalHom, ← vert_comp, ← vert_comp]
    refine congrArg vert ?_
    rw [← cancel_mono (totalHom hP (isFull_tripleRight hP X' Y' W')), Category.assoc,
      Category.assoc, totalHom_comp hP full' _ (isFull_tripleLeft hP X' Y' W') (hc X' Y' W'), hr,
      ← Category.assoc, totalHom_comp hP full _ (isFull_tripleLeft hP X Y W) (hc X Y W), hl]
  exact Mor.ext_of_isSquare hP (f := ⟨_, _, tenHom hP (tenHom hP f g) h⟩)
    (g := ⟨_, _, tenHom hP f (tenHom hP g h)⟩) (isCocart_id _) (isSquare_self hP _) sq
    (append_assoc X Y W) (append_assoc X' Y' W') (Category.id_comp _) (Category.id_comp _)

end Fam

end HigherCat.GammaFibred
