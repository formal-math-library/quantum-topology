import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaFamilies

/-!
# Concatenation of families and the tensor product of arrows of totals

The lift of a concatenated family maps to the lift of the pair of the two totals, and this gives
an isomorphism of totals. So two arrows of totals have a tensor product between the totals of
the concatenated families; it is natural in squares.

## Main definitions and results

* `HigherCat.GammaFibred.Fam.append`, `HigherCat.GammaFibred.Fam.tenHom`
* `HigherCat.GammaFibred.Fam.isSquare_tenHom`
-/

universe u

open CategoryTheory

namespace HigherCat.GammaFibred

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P)

/-- An identification of objects of a fibre does not move the base. -/
theorem comp_eqToHom_base {Z : Grothendieck P} {n : K} {x y : P.obj (((1 : ℕ) : SegalGamma), n)}
    (f : Z ⟶ pt P 1 n x) (h : x = y) :
    (f ≫ eqToHom (congrArg (pt P 1 n) h)).base = f.base := by
  subst h
  simp

/-- Pushes commute with identifications. -/
theorem eqToHom_push {n m : K} (θ : n ⟶ m) {x y : P.obj (((1 : ℕ) : SegalGamma), n)}
    (h : x = y) :
    eqToHom (congrArg (pt P 1 n) h) ≫ push (hom₂ (𝟙 _) θ) y =
      push (hom₂ (𝟙 _) θ) x ≫ eqToHom (congrArg (pt P 1 m)
        (congrArg (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj h)) := by
  subst h
  simp

namespace Fam

variable {n m : K}

/-- The family of two objects. -/
abbrev pair (x y : P.obj (((1 : ℕ) : SegalGamma), n)) : Fam P n :=
  ⟨2, Fin.cases x (Fin.cases y fun i => i.elim0)⟩

/-- The concatenation of two families. -/
abbrev append (X Y : Fam P n) : Fam P n :=
  ⟨X.len + Y.len, Fin.append X.obj Y.obj⟩

section Blocks

variable (X Y : Fam P n)

/-- The arrow to the first block. -/
noncomputable def leftArr : (X.append Y).lift hP ⟶ X.lift hP :=
  toLift hP (hom₂ (SegalGamma.collapseLeft X.len Y.len) (𝟙 n))
    (fun a => (X.append Y).proj hP (a.castAdd Y.len) ≫
      eqToHom (congrArg (pt P 1 n) (Fin.append_left X.obj Y.obj a))) fun a => by
    rw [comp_eqToHom_base _ (Fin.append_left X.obj Y.obj a), proj_base hP]
    exact Prod.ext (SegalGamma.collapseLeft_comp_segal _ _ _).symm (Category.comp_id _).symm

/-- The arrow to the second block. -/
noncomputable def rightArr : (X.append Y).lift hP ⟶ Y.lift hP :=
  toLift hP (hom₂ (SegalGamma.collapseRight X.len Y.len) (𝟙 n))
    (fun a => (X.append Y).proj hP (a.natAdd X.len) ≫
      eqToHom (congrArg (pt P 1 n) (Fin.append_right X.obj Y.obj a))) fun a => by
    rw [comp_eqToHom_base _ (Fin.append_right X.obj Y.obj a), proj_base hP]
    exact Prod.ext (SegalGamma.collapseRight_comp_segal _ _ _).symm (Category.comp_id _).symm

/-- The entries of the first block. -/
@[reassoc]
theorem leftArr_proj (a : Fin X.len) :
    leftArr hP X Y ≫ X.proj hP a = (X.append Y).proj hP (a.castAdd Y.len) ≫
      eqToHom (congrArg (pt P 1 n) (Fin.append_left X.obj Y.obj a)) :=
  toLift_proj hP _ _ _ a

/-- The entries of the second block. -/
@[reassoc]
theorem rightArr_proj (a : Fin Y.len) :
    rightArr hP X Y ≫ Y.proj hP a = (X.append Y).proj hP (a.natAdd X.len) ≫
      eqToHom (congrArg (pt P 1 n) (Fin.append_right X.obj Y.obj a)) :=
  toLift_proj hP _ _ _ a

/-- The base of the arrow to the first block. -/
theorem leftArr_base :
    (leftArr hP X Y).base = hom₂ (SegalGamma.collapseLeft X.len Y.len) (𝟙 n) :=
  toLift_base hP _ _ _

/-- The base of the arrow to the second block. -/
theorem rightArr_base :
    (rightArr hP X Y).base = hom₂ (SegalGamma.collapseRight X.len Y.len) (𝟙 n) :=
  toLift_base hP _ _ _

/-- The arrow to the first block is cocartesian. -/
theorem isCocart_leftArr : IsCocart (leftArr hP X Y) :=
  isCocart_of_proj hP fun a => by
    rw [leftArr_proj]
    exact (isCocart_proj hP _ _).comp (isCocart_eqToHom _)

/-- The arrow to the second block is cocartesian. -/
theorem isCocart_rightArr : IsCocart (rightArr hP X Y) :=
  isCocart_of_proj hP fun a => by
    rw [rightArr_proj]
    exact (isCocart_proj hP _ _).comp (isCocart_eqToHom _)

/-- The entries of the arrow to the pair of the totals of the blocks. -/
noncomputable def mergeEntry : ∀ a : Fin 2,
    (X.append Y).lift hP ⟶ pt P 1 n ((pair (X.total hP) (Y.total hP)).obj a) :=
  Fin.cases (leftArr hP X Y ≫ X.toTotal hP)
    (Fin.cases (rightArr hP X Y ≫ Y.toTotal hP) fun i => i.elim0)

/-- The bases of these entries. -/
theorem mergeEntry_base : ∀ a : Fin 2, (mergeEntry hP X Y a).base =
    hom₂ (SegalGamma.merge X.len Y.len) (𝟙 n) ≫ hom₂ (SegalGamma.segalMorphism 2 a) (𝟙 n) :=
  Fin.cases ((congrArg₂ CategoryStruct.comp (leftArr_base hP X Y) (toTotal_base hP X)).trans
      (Prod.ext (SegalGamma.merge_comp_segalMorphism_zero _ _).symm rfl))
    (Fin.cases ((congrArg₂ CategoryStruct.comp (rightArr_base hP X Y) (toTotal_base hP Y)).trans
      (Prod.ext (SegalGamma.merge_comp_segalMorphism_one _ _).symm rfl)) fun i => i.elim0)

/-- The arrow to the pair of the totals of the blocks. -/
noncomputable def mergeArr :
    (X.append Y).lift hP ⟶ (pair (X.total hP) (Y.total hP)).lift hP :=
  toLift hP (X := pair (X.total hP) (Y.total hP))
    (hom₂ (SegalGamma.merge X.len Y.len) (𝟙 n)) (mergeEntry hP X Y) (mergeEntry_base hP X Y)

/-- The entries of the arrow to the pair of totals. -/
@[reassoc]
theorem mergeArr_proj (a : Fin 2) :
    mergeArr hP X Y ≫ (pair (X.total hP) (Y.total hP)).proj hP a = mergeEntry hP X Y a :=
  toLift_proj hP (X := pair (X.total hP) (Y.total hP)) _ _ _ a

/-- The arrow to the pair of totals is full. -/
theorem isFull_mergeArr : IsFull hP (mergeArr hP X Y) (𝟙 n) := by
  have e := toLift_base hP (X := pair (X.total hP) (Y.total hP))
    (hom₂ (SegalGamma.merge X.len Y.len) (𝟙 n)) (mergeEntry hP X Y) (mergeEntry_base hP X Y)
  exact ⟨(congrArg (fun b => CategoryStruct.comp b (SegalGamma.foldMorphism 2))
    (congrArg Prod.fst e)).trans (SegalGamma.merge_comp_foldMorphism _ _), congrArg Prod.snd e⟩

/-- The arrow to the pair of totals is cocartesian. -/
theorem isCocart_mergeArr : IsCocart (mergeArr hP X Y) :=
  isCocart_of_proj hP (X := pair (X.total hP) (Y.total hP)) fun a => by
    rw [mergeArr_proj]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact (isCocart_leftArr hP X Y).comp (isCocart_toTotal hP X)
    · exact (isCocart_rightArr hP X Y).comp (isCocart_toTotal hP Y)

/-- The isomorphism of the total of a concatenation with the total of the pair of totals. -/
noncomputable def mergeHom :
    (X.append Y).total hP ⟶ (pair (X.total hP) (Y.total hP)).total hP :=
  totalHom hP (isFull_mergeArr hP X Y)

instance : IsIso (mergeHom hP X Y) :=
  isIso_totalHom hP _ (isCocart_mergeArr hP X Y)

end Blocks

section Pair

variable {x y : P.obj (((1 : ℕ) : SegalGamma), n)} {x' y' : P.obj (((1 : ℕ) : SegalGamma), m)}
  {θ : n ⟶ m} (e : pt P 1 n x ⟶ pt P 1 m x') (e' : pt P 1 n y ⟶ pt P 1 m y')
  (he : e.base = hom₂ (𝟙 _) θ) (he' : e'.base = hom₂ (𝟙 _) θ)

/-- The two arrows between the entries of two pairs. -/
def pairEntry : ∀ a : Fin 2, pt P 1 n ((pair x y).obj a) ⟶ pt P 1 m ((pair x' y').obj a) :=
  Fin.cases e (Fin.cases e' fun i => i.elim0)

/-- The arrow of lifts of pairs of two arrows. -/
noncomputable def pairArr : (pair x y).lift hP ⟶ (pair x' y').lift hP :=
  entrywise hP (x := (pair x y).obj) (y := (pair x' y').obj) (pairEntry e e')
    (Fin.cases he (Fin.cases he' fun i => i.elim0))

/-- The entries of an arrow of pairs. -/
@[reassoc]
theorem pairArr_proj (a : Fin 2) :
    pairArr hP e e' he he' ≫ (pair x' y').proj hP a = (pair x y).proj hP a ≫ pairEntry e e' a :=
  entrywise_proj hP (x := (pair x y).obj) (y := (pair x' y').obj) _ _ a

/-- An arrow of pairs is full. -/
theorem isFull_pairArr : IsFull hP (pairArr hP e e' he he') θ :=
  isFull_entrywise hP (x := (pair x y).obj) (y := (pair x' y').obj) _ _

end Pair

section Ten

/-- The arrow of totals of pairs of two arrows. -/
noncomputable def pairHom {x y x' y' : P.obj (((1 : ℕ) : SegalGamma), n)} (f : x ⟶ x')
    (g : y ⟶ y') : (pair x y).total hP ⟶ (pair x' y').total hP :=
  totalHom hP (isFull_pairArr hP (vert f) (vert g) (vert_base f) (vert_base g))

/-- Arrows of pairs compose. -/
theorem pairHom_comp {x y x' y' x'' y'' : P.obj (((1 : ℕ) : SegalGamma), n)} (f : x ⟶ x')
    (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    pairHom hP f g ≫ pairHom hP f' g' = pairHom hP (f ≫ f') (g ≫ g') := by
  refine totalHom_comp hP _ _ _ (hom_ext_entries hP (X := pair x'' y'') ?_ fun a => ?_)
  · simp only [pairArr, Grothendieck.comp_base]
    rw [entrywise_base, entrywise_base, entrywise_base]
    exact Category.comp_id _
  · rw [Category.assoc, pairArr_proj, pairArr_proj_assoc, pairArr_proj]
    refine congrArg ((pair x y).proj hP a ≫ ·) ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact (vert_comp f f').symm
    · exact (vert_comp g g').symm

/-- Arrows of pairs of identities. -/
theorem pairHom_id (x y : P.obj (((1 : ℕ) : SegalGamma), n)) :
    pairHom hP (𝟙 x) (𝟙 y) = 𝟙 _ := by
  refine vert_injective ?_
  rw [pairHom, vert_totalHom, vert_id ((pair x y).total hP), ← onTotal_id hP]
  refine onTotal_congr hP _ _ (hom_ext_entries hP (X := pair x y) ?_ fun a => ?_)
  · simp only [pairArr]
    rw [entrywise_base]
    rfl
  · rw [pairArr_proj, Category.id_comp]
    refine Eq.trans (congrArg ((pair x y).proj hP a ≫ ·) ?_) (Category.comp_id _)
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
    · exact vert_id x
    · exact vert_id y

variable {X Y X' Y' X'' Y'' : Fam P n}

/-- The tensor product of two arrows of totals. -/
noncomputable def tenHom (f : X.total hP ⟶ X'.total hP) (g : Y.total hP ⟶ Y'.total hP) :
    (X.append Y).total hP ⟶ (X'.append Y').total hP :=
  mergeHom hP X Y ≫ pairHom hP f g ≫ inv (mergeHom hP X' Y')

/-- The tensor product followed by the comparison. -/
theorem tenHom_mergeHom (f : X.total hP ⟶ X'.total hP) (g : Y.total hP ⟶ Y'.total hP) :
    tenHom hP f g ≫ mergeHom hP X' Y' = mergeHom hP X Y ≫ pairHom hP f g := by
  rw [tenHom, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The tensor product of composites. -/
theorem tenHom_comp (f : X.total hP ⟶ X'.total hP) (f' : X'.total hP ⟶ X''.total hP)
    (g : Y.total hP ⟶ Y'.total hP) (g' : Y'.total hP ⟶ Y''.total hP) :
    tenHom hP (f ≫ f') (g ≫ g') = tenHom hP f g ≫ tenHom hP f' g' := by
  rw [← cancel_mono (mergeHom hP X'' Y''), Category.assoc, tenHom_mergeHom, tenHom_mergeHom,
    ← Category.assoc, tenHom_mergeHom, Category.assoc, pairHom_comp]

/-- The tensor product of identities. -/
theorem tenHom_id : tenHom hP (𝟙 (X.total hP)) (𝟙 (Y.total hP)) = 𝟙 _ := by
  rw [tenHom, pairHom_id, Category.id_comp, IsIso.hom_inv_id]

variable {X₁ Y₁ X₁' Y₁' : Fam P m} {θ : n ⟶ m}
  {aX : X.lift hP ⟶ X₁.lift hP} {aY : Y.lift hP ⟶ Y₁.lift hP}
  {aX' : X'.lift hP ⟶ X₁'.lift hP} {aY' : Y'.lift hP ⟶ Y₁'.lift hP}
  {hX : IsFull hP aX θ} {hY : IsFull hP aY θ} {hX' : IsFull hP aX' θ} {hY' : IsFull hP aY' θ}
  {a : (X.append Y).lift hP ⟶ (X₁.append Y₁).lift hP}
  {a' : (X'.append Y').lift hP ⟶ (X₁'.append Y₁').lift hP}

/-- An arrow of concatenations which respects the blocks respects the pairs of totals. -/
theorem mergeArr_naturality (ha : IsFull hP a θ)
    (eL : a ≫ leftArr hP X₁ Y₁ = leftArr hP X Y ≫ aX)
    (eR : a ≫ rightArr hP X₁ Y₁ = rightArr hP X Y ≫ aY) :
    a ≫ mergeArr hP X₁ Y₁ = mergeArr hP X Y ≫
      pairArr hP (onTotal hP hX) (onTotal hP hY) (onTotal_base hP hX) (onTotal_base hP hY) := by
  refine hom_ext_entries hP (X := pair (X₁.total hP) (Y₁.total hP)) ?_ fun c => ?_
  · exact (congrArg₂ (· ≫ ·) ha.2 (isFull_mergeArr hP X₁ Y₁).2).trans
      ((Category.comp_id θ).trans ((Category.id_comp θ).symm.trans
        (congrArg₂ (· ≫ ·) (isFull_mergeArr hP X Y).2 (isFull_pairArr hP _ _ _ _).2).symm))
  · rw [Category.assoc, mergeArr_proj, Category.assoc, pairArr_proj, mergeArr_proj_assoc]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) c
    · change a ≫ leftArr hP X₁ Y₁ ≫ X₁.toTotal hP =
        (leftArr hP X Y ≫ X.toTotal hP) ≫ onTotal hP hX
      rw [Category.assoc, toTotal_onTotal, reassoc_of% eL]
    · change a ≫ rightArr hP X₁ Y₁ ≫ Y₁.toTotal hP =
        (rightArr hP X Y ≫ Y.toTotal hP) ≫ onTotal hP hY
      rw [Category.assoc, toTotal_onTotal, reassoc_of% eR]

/-- The tensor product preserves squares. -/
theorem isSquare_tenHom (ha : IsFull hP a θ) (ha' : IsFull hP a' θ)
    (eL : a ≫ leftArr hP X₁ Y₁ = leftArr hP X Y ≫ aX)
    (eR : a ≫ rightArr hP X₁ Y₁ = rightArr hP X Y ≫ aY)
    (eL' : a' ≫ leftArr hP X₁' Y₁' = leftArr hP X' Y' ≫ aX')
    (eR' : a' ≫ rightArr hP X₁' Y₁' = rightArr hP X' Y' ≫ aY')
    {f : X.total hP ⟶ X'.total hP} {g : Y.total hP ⟶ Y'.total hP}
    {f₁ : X₁.total hP ⟶ X₁'.total hP} {g₁ : Y₁.total hP ⟶ Y₁'.total hP}
    (sf : IsSquare hP hX hX' f f₁) (sg : IsSquare hP hY hY' g g₁) :
    IsSquare hP ha ha' (tenHom hP f g) (tenHom hP f₁ g₁) := by
  let hβ := isFull_pairArr hP (onTotal hP hX) (onTotal hP hY) (onTotal_base hP hX)
    (onTotal_base hP hY)
  let hβ' := isFull_pairArr hP (onTotal hP hX') (onTotal hP hY') (onTotal_base hP hX')
    (onTotal_base hP hY')
  let hw := isFull_pairArr hP (vert f) (vert g) (vert_base f) (vert_base g)
  let hw₁ := isFull_pairArr hP (vert f₁) (vert g₁) (vert_base f₁) (vert_base g₁)
  have n₁ := mergeArr_naturality hP (hX := hX) (hY := hY) ha eL eR
  have n₁' := mergeArr_naturality hP (hX := hX') (hY := hY') ha' eL' eR'
  have hsq : vert (pairHom hP f g) ≫ onTotal hP hβ' =
      onTotal hP hβ ≫ vert (pairHom hP f₁ g₁) := by
    rw [pairHom, pairHom, vert_totalHom, vert_totalHom, onTotal_comp, onTotal_comp]
    refine onTotal_congr hP _ _ (hom_ext_entries hP (X := pair (X₁'.total hP) (Y₁'.total hP))
      ?_ fun c => ?_)
    · exact (congrArg₂ (· ≫ ·) hw.2 hβ'.2).trans
        ((Category.id_comp θ).trans ((Category.comp_id θ).symm.trans
          (congrArg₂ (· ≫ ·) hβ.2 hw₁.2).symm))
    · rw [Category.assoc, pairArr_proj, pairArr_proj_assoc, Category.assoc, pairArr_proj,
        pairArr_proj_assoc]
      refine congrArg ((pair (X.total hP) (Y.total hP)).proj hP c ≫ ·) ?_
      refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) c
      · exact sf
      · exact sg
  have := isIso_vert (mergeHom hP X₁' Y₁')
  rw [IsSquare, ← cancel_mono (vert (mergeHom hP X₁' Y₁')), Category.assoc, Category.assoc,
    ← vert_comp, tenHom_mergeHom, vert_comp, mergeHom, mergeHom, vert_totalHom, vert_totalHom,
    onTotal_comp, onTotal_congr hP _ ((isFull_mergeArr hP X' Y').comp hP hβ') n₁',
    ← onTotal_comp hP (isFull_mergeArr hP X' Y') hβ', ← vert_totalHom hP (isFull_mergeArr hP X' Y'),
    ← Category.assoc, ← vert_comp, ← mergeHom, tenHom_mergeHom, vert_comp, Category.assoc, hsq,
    mergeHom, vert_totalHom, ← Category.assoc, onTotal_comp,
    ← onTotal_congr hP (ha.comp hP (isFull_mergeArr hP X₁ Y₁)) _ n₁, ← onTotal_comp,
    Category.assoc]

end Ten

end Fam

end HigherCat.GammaFibred
