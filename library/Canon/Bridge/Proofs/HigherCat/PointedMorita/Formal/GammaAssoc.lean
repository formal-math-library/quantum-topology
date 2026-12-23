import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaConcat

/-!
# Associativity and units of the tensor product of arrows of totals

The tensor product of arrows of totals is strictly associative and unital, and commutes with
restriction.

## Main results

* `HigherCat.GammaFibred.Fam.tenHom_assoc`, `HigherCat.GammaFibred.Fam.nil_tenHom`,
  `HigherCat.GammaFibred.Fam.tenHom_nil`, `HigherCat.GammaFibred.Fam.resHom_tenHom`
-/

universe u

open CategoryTheory

namespace HigherCat.GammaFibred

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P)

namespace Fam

variable {n m : K}

/-- Restriction commutes with concatenation. -/
theorem res_append (θ : n ⟶ m) (X Y : Fam P n) :
    (X.append Y).res θ = (X.res θ).append (Y.res θ) := by
  refine ext' rfl fun a => ?_
  refine Fin.addCases (fun b => ?_) (fun b => ?_) a <;> simp [res]

/-- Composites of arrows that do not move `K` do not move it. -/
theorem comp_base_snd {a b c : SegalGamma} {x : P.obj (a, n)} {y : P.obj (b, n)} {z : P.obj (c, n)}
    {f : (⟨(a, n), x⟩ : Grothendieck P) ⟶ ⟨(b, n), y⟩}
    {g : (⟨(b, n), y⟩ : Grothendieck P) ⟶ ⟨(c, n), z⟩}
    (hf : @Eq (n ⟶ n) f.base.2 (𝟙 n)) (hg : @Eq (n ⟶ n) g.base.2 (𝟙 n)) :
    @Eq (n ⟶ n) (f ≫ g).base.2 (𝟙 n) :=
  (congrArg₂ (fun (s t : n ⟶ n) => s ≫ t) hf hg).trans (Category.id_comp _)

/-- An arrow of totals is a square over identities with itself. -/
theorem isSquare_self {X Y : Fam P n} (f : X.total hP ⟶ Y.total hP) :
    IsSquare hP (isFull_id hP X) (isFull_id hP Y) f f := by
  rw [IsSquare, onTotal_id, onTotal_id, Category.comp_id, Category.id_comp]

/-- Entries at equal places, with identifications. -/
theorem proj_comp_eqToHom_congr (X : Fam P n) {a b : Fin X.len} (e : a = b)
    {w : P.obj (((1 : ℕ) : SegalGamma), n)} (h : pt P 1 n (X.obj a) = pt P 1 n w)
    (h' : pt P 1 n (X.obj b) = pt P 1 n w) :
    X.proj hP a ≫ eqToHom h = X.proj hP b ≫ eqToHom h' := by
  subst e
  rfl

section Res

variable (θ : n ⟶ m) (X Y : Fam P n)

/-- The arrow of a restriction, into the concatenation of the restrictions. -/
theorem resArr_leftArr :
    (resArr hP θ (X.append Y) ≫ eqToHom (congrArg (lift hP) (res_append θ X Y))) ≫
        leftArr hP (X.res θ) (Y.res θ) = leftArr hP X Y ≫ resArr hP θ X := by
  refine hom_ext_entries hP ?_ fun a => ?_
  · exact (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (isFull_resArr hP θ (X.append Y)).2
      (eqToHom_base_snd hP (res_append θ X Y))) (congrArg Prod.snd (leftArr_base hP _ _))).trans
      ((Category.comp_id _).trans ((Category.comp_id θ).trans ((Category.id_comp θ).symm.trans
        (congrArg₂ (· ≫ ·) (congrArg Prod.snd (leftArr_base hP X Y))
          (isFull_resArr hP θ X).2).symm)))
  · simp only [Category.assoc]
    rw [resArr_proj, leftArr_proj, leftArr_proj_assoc,
      eqToHom_push θ (Fin.append_left X.obj Y.obj a),
      reassoc_of% eqToHom_proj hP (res_append θ X Y), reassoc_of% resArr_proj hP θ (X.append Y)]
    simp only [eqToHom_trans]
    rfl

/-- The arrow of a restriction, into the concatenation of the restrictions. -/
theorem resArr_rightArr :
    (resArr hP θ (X.append Y) ≫ eqToHom (congrArg (lift hP) (res_append θ X Y))) ≫
        rightArr hP (X.res θ) (Y.res θ) = rightArr hP X Y ≫ resArr hP θ Y := by
  refine hom_ext_entries hP ?_ fun a => ?_
  · exact (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (isFull_resArr hP θ (X.append Y)).2
      (eqToHom_base_snd hP (res_append θ X Y))) (congrArg Prod.snd (rightArr_base hP _ _))).trans
      ((Category.comp_id _).trans ((Category.comp_id θ).trans ((Category.id_comp θ).symm.trans
        (congrArg₂ (· ≫ ·) (congrArg Prod.snd (rightArr_base hP X Y))
          (isFull_resArr hP θ Y).2).symm)))
  · simp only [Category.assoc]
    rw [resArr_proj, rightArr_proj, rightArr_proj_assoc,
      eqToHom_push θ (Fin.append_right X.obj Y.obj a),
      reassoc_of% eqToHom_proj hP (res_append θ X Y), reassoc_of% resArr_proj hP θ (X.append Y)]
    simp only [eqToHom_trans]
    rfl

/-- Restriction commutes with the tensor product. -/
theorem resHom_tenHom {X' Y' : Fam P n} (f : X.total hP ⟶ X'.total hP)
    (g : Y.total hP ⟶ Y'.total hP) :
    (⟨_, _, resHom hP θ (tenHom hP f g)⟩ : Mor hP m) =
      ⟨_, _, tenHom hP (resHom hP θ f) (resHom hP θ g)⟩ := by
  have ha : ∀ U V : Fam P n, IsFull hP
      (resArr hP θ (U.append V) ≫ eqToHom (congrArg (lift hP) (res_append θ U V))) θ := fun U V =>
    have h := (isFull_resArr hP θ (U.append V)).comp hP (isFull_eqToHom hP (res_append θ U V))
    ⟨h.1, h.2.trans (Category.comp_id θ)⟩
  refine Mor.ext_of_isSquare hP (isCocart_resArr hP θ (X.append Y))
    (f := ⟨_, _, resHom hP θ (tenHom hP f g)⟩)
    (g := ⟨_, _, tenHom hP (resHom hP θ f) (resHom hP θ g)⟩)
    (isSquare_resHom hP θ (tenHom hP f g)) ?_ (res_append θ X Y) (res_append θ X' Y')
    (β := resArr hP θ (X.append Y) ≫ eqToHom (congrArg (lift hP) (res_append θ X Y)))
    (β' := resArr hP θ (X'.append Y') ≫ eqToHom (congrArg (lift hP) (res_append θ X' Y')))
    rfl rfl (hβ := ha X Y) (hβ' := ha X' Y')
  exact isSquare_tenHom hP (hX := isFull_resArr hP θ X) (hY := isFull_resArr hP θ Y)
    (hX' := isFull_resArr hP θ X') (hY' := isFull_resArr hP θ Y') (ha X Y) (ha X' Y')
    (resArr_leftArr hP θ X Y) (resArr_rightArr hP θ X Y) (resArr_leftArr hP θ X' Y')
    (resArr_rightArr hP θ X' Y') (isSquare_resHom hP θ f) (isSquare_resHom hP θ g)

end Res

section Section

variable {X Y X' Y' Z Z' : Fam P n}

/-- A tensor product which is determined by one of its factors, through a section of the
comparison with the pair. -/
theorem isSquare_tenHom_of_section {s : (X.append Y).lift hP ⟶ Z.lift hP}
    {s' : (X'.append Y').lift hP ⟶ Z'.lift hP} (hs : IsFull hP s (𝟙 n))
    (hs' : IsFull hP s' (𝟙 n)) (hc : IsCocart s') (f : X.total hP ⟶ X'.total hP)
    (g : Y.total hP ⟶ Y'.total hP) (k : Z.total hP ⟶ Z'.total hP)
    (ι : pt P 1 n (Z.total hP) ⟶ (pair (X.total hP) (Y.total hP)).lift hP)
    (ι' : pt P 1 n (Z'.total hP) ⟶ (pair (X'.total hP) (Y'.total hP)).lift hP)
    (hι : (ι ≫ (pair (X.total hP) (Y.total hP)).toTotal hP).base = 𝟙 _)
    (hι' : (ι' ≫ (pair (X'.total hP) (Y'.total hP)).toTotal hP).base = 𝟙 _)
    (e : mergeArr hP X Y = (s ≫ Z.toTotal hP) ≫ ι)
    (e' : mergeArr hP X' Y' = (s' ≫ Z'.toTotal hP) ≫ ι')
    (ek : ι ≫ pairArr hP (vert f) (vert g) (vert_base f) (vert_base g) = vert k ≫ ι') :
    IsSquare hP hs hs' (tenHom hP f g) k := by
  obtain ⟨κ, hκ⟩ := exists_vert_eq _ hι
  obtain ⟨κ', hκ'⟩ := exists_vert_eq _ hι'
  have key : ∀ {A B C : Fam P n} {t : (A.append B).lift hP ⟶ C.lift hP}
      (ht : IsFull hP t (𝟙 n)) {j : pt P 1 n (C.total hP) ⟶ (pair (A.total hP)
          (B.total hP)).lift hP}
      {c : C.total hP ⟶ (pair (A.total hP) (B.total hP)).total hP}
      (_ : vert c = j ≫ (pair (A.total hP) (B.total hP)).toTotal hP)
      (_ : mergeArr hP A B = (t ≫ C.toTotal hP) ≫ j),
      mergeHom hP A B = totalHom hP ht ≫ c := by
    intro A B C t ht j c hj he
    refine vert_injective ?_
    rw [vert_comp, vert_totalHom, mergeHom, vert_totalHom]
    refine (onTotal_unique hP _ ?_ ?_).symm
    · rw [Grothendieck.comp_base, onTotal_base, vert_base]
      exact Category.comp_id _
    · rw [toTotal_onTotal_assoc, hj, he, Category.assoc, Category.assoc]
  have h := key hs hκ e
  have h' := key hs' hκ' e'
  have : IsIso (totalHom hP hs') := isIso_totalHom hP hs' hc
  have : IsIso κ' := by
    have : IsIso (totalHom hP hs' ≫ κ') := h' ▸ inferInstance
    exact IsIso.of_isIso_comp_left (totalHom hP hs') κ'
  have hk : κ ≫ pairHom hP f g = k ≫ κ' := by
    refine vert_injective ?_
    rw [vert_comp, vert_comp, hκ, hκ', pairHom, vert_totalHom, Category.assoc, toTotal_onTotal,
      reassoc_of% ek]
  unfold IsSquare
  rw [← vert_totalHom, ← vert_totalHom, ← vert_comp, ← vert_comp]
  refine congrArg vert ?_
  rw [← cancel_mono κ', Category.assoc, Category.assoc, ← h', ← hk, ← Category.assoc
      (totalHom hP hs),
    ← h, tenHom_mergeHom]

end Section

section Unit

/-- The empty family. -/
abbrev nil (P : SegalGamma × K ⥤ Cat.{u, u}) (n : K) : Fam P n :=
  ⟨0, fun i => i.elim0⟩

/-- Arrows into the lift of the empty family are determined by their component in `K`. -/
theorem hom_nil_ext {Z : Grothendieck P} {h h' : Z ⟶ (nil P n).lift hP}
    (hb : h.base.2 = h'.base.2) : h = h' :=
  hom_ext_entries hP hb fun a => a.elim0

/-- The arrow into the lift of the empty family over an object of the fibre at `⟨1⟩`. -/
noncomputable def toNil (z : P.obj (((1 : ℕ) : SegalGamma), n)) :
    pt P 1 n z ⟶ (nil P n).lift hP :=
  toLift hP (X := nil P n) (hom₂ (SegalGamma.ofFun fun _ => 0) (𝟙 n)) (fun a => a.elim0)
    fun a => a.elim0

/-- The base of the arrow into the empty family. -/
theorem toNil_base (z : P.obj (((1 : ℕ) : SegalGamma), n)) :
    (toNil hP z).base = hom₂ (SegalGamma.ofFun fun _ => 0) (𝟙 n) :=
  toLift_base hP (X := nil P n) _ _ _

/-- The empty family before another. -/
theorem nil_append (X : Fam P n) : (nil P n).append X = X := by
  refine ext' (Nat.zero_add _) fun a => ?_
  refine Fin.addCases (fun b => b.elim0) (fun b => ?_) a
  have e : b = Fin.cast (Nat.zero_add X.len) (b.natAdd 0) := Fin.ext (Nat.zero_add (b : ℕ)).symm
  exact (Fin.append_right (nil P n).obj X.obj b).trans (congrArg X.obj e)

/-- The empty family after another. -/
theorem append_nil (X : Fam P n) : X.append (nil P n) = X := by
  refine ext' (Nat.add_zero _) fun a => ?_
  refine Fin.addCases (fun b => ?_) (fun b => b.elim0) a
  exact (Fin.append_left X.obj _ b).trans (congrArg X.obj (Fin.ext rfl))

/-- The arrow to the second block beside an empty one is an identification. -/
theorem rightArr_nil (X : Fam P n) :
    rightArr hP (nil P n) X = eqToHom (congrArg (lift hP) (nil_append X)) := by
  refine hom_ext_entries hP ((congrArg Prod.snd (rightArr_base hP _ _)).trans
    (eqToHom_base_snd hP (nil_append X)).symm) fun a => ?_
  rw [rightArr_proj, eqToHom_proj hP (nil_append X)]
  exact proj_comp_eqToHom_congr hP _ (Fin.ext (by simp)) _ _

/-- The arrow to the first block beside an empty one is an identification. -/
theorem leftArr_nil (X : Fam P n) :
    leftArr hP X (nil P n) = eqToHom (congrArg (lift hP) (append_nil X)) := by
  refine hom_ext_entries hP ((congrArg Prod.snd (leftArr_base hP _ _)).trans
    (eqToHom_base_snd hP (append_nil X)).symm) fun a => ?_
  rw [leftArr_proj, eqToHom_proj hP (append_nil X)]
  exact proj_comp_eqToHom_congr hP _ (Fin.ext rfl) _ _

/-- The section of a pair whose first object is the total of the empty family. -/
noncomputable def nilPair (z : P.obj (((1 : ℕ) : SegalGamma), n)) :
    pt P 1 n z ⟶ (pair ((nil P n).total hP) z).lift hP :=
  toLift hP (X := pair ((nil P n).total hP) z) (hom₂ (SegalGamma.ofFun fun _ => 2) (𝟙 n))
    (Fin.cases (toNil hP z ≫ (nil P n).toTotal hP) (Fin.cases (𝟙 _) fun i => i.elim0))
    (Fin.cases ((congrArg₂ CategoryStruct.comp (toNil_base hP z) (toTotal_base hP (nil P n))).trans
        (Prod.ext SegalGamma.ofFun_zero_comp_fold.1 rfl))
      (Fin.cases (Prod.ext SegalGamma.ofFun_insert_comp.1.1.symm (Category.comp_id _).symm)
        fun i => i.elim0))

/-- The section of a pair whose second object is the total of the empty family. -/
noncomputable def pairNil (z : P.obj (((1 : ℕ) : SegalGamma), n)) :
    pt P 1 n z ⟶ (pair z ((nil P n).total hP)).lift hP :=
  toLift hP (X := pair z ((nil P n).total hP)) (hom₂ (SegalGamma.ofFun fun _ => 1) (𝟙 n))
    (Fin.cases (𝟙 _) (Fin.cases (toNil hP z ≫ (nil P n).toTotal hP) fun i => i.elim0))
    (Fin.cases (Prod.ext SegalGamma.ofFun_insert_comp.1.2.symm (Category.comp_id _).symm)
      (Fin.cases
        ((congrArg₂ CategoryStruct.comp (toNil_base hP z) (toTotal_base hP (nil P n))).trans
          (Prod.ext SegalGamma.ofFun_zero_comp_fold.2 rfl))
        fun i => i.elim0))

/-- The empty identity before an arrow. -/
theorem nil_tenHom {X X' : Fam P n} (f : X.total hP ⟶ X'.total hP) :
    (⟨_, _, tenHom hP (𝟙 ((nil P n).total hP)) f⟩ : Mor hP n) = ⟨X, X', f⟩ := by
  have hr : ∀ W : Fam P n, IsFull hP (rightArr hP (nil P n) W) (𝟙 n) := fun W => by
    rw [rightArr_nil]
    exact isFull_eqToHom hP (nil_append W)
  have hb : ∀ z, (nilPair hP z).base = hom₂ (SegalGamma.ofFun fun _ => 2) (𝟙 n) := fun z =>
    toLift_base hP (X := pair ((nil P n).total hP) z) _ _ _
  have hp : ∀ z a, nilPair hP z ≫ (pair ((nil P n).total hP) z).proj hP a =
      Fin.cases (motive := fun a => pt P 1 n z ⟶
          pt P 1 n ((pair ((nil P n).total hP) z).obj a))
        (toNil hP z ≫ (nil P n).toTotal hP) (Fin.cases (𝟙 _) fun i => i.elim0) a := fun z a =>
    toLift_proj hP (X := pair ((nil P n).total hP) z) _ _ _ a
  have hm : ∀ W : Fam P n, mergeArr hP (nil P n) W =
      (rightArr hP (nil P n) W ≫ W.toTotal hP) ≫ nilPair hP (W.total hP) := fun W => by
    refine hom_ext_entries hP (X := pair ((nil P n).total hP) (W.total hP)) ?_ fun a => ?_
    · exact (isFull_mergeArr hP _ W).2.trans (comp_base_snd
        (comp_base_snd (hr W).2 (congrArg Prod.snd (toTotal_base hP W)))
        (congrArg Prod.snd (hb _))).symm
    · rw [mergeArr_proj, Category.assoc (rightArr hP (nil P n) W ≫ W.toTotal hP), hp]
      refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
      · refine Eq.trans (congrArg (· ≫ (nil P n).toTotal hP) (hom_nil_ext hP ?_))
          (Category.assoc _ _ _)
        exact (congrArg Prod.snd (leftArr_base hP _ W)).trans (comp_base_snd
          (comp_base_snd (hr W).2 (congrArg Prod.snd (toTotal_base hP W)))
          (congrArg Prod.snd (toNil_base hP (W.total hP)))).symm
      · exact (Category.comp_id _).symm
  have sq := isSquare_tenHom_of_section hP (hr X) (hr X') (isCocart_rightArr hP _ X')
    (𝟙 _) f f (nilPair hP _) (nilPair hP _) ?_ ?_ (hm X) (hm X') ?_
  · exact Mor.ext_of_isSquare hP (f := ⟨_, _, tenHom hP (𝟙 ((nil P n).total hP)) f⟩)
      (g := ⟨X, X', f⟩) (isCocart_id _) (isSquare_self hP _) sq (nil_append X) (nil_append X')
      ((Category.id_comp _).trans (rightArr_nil hP X).symm)
      ((Category.id_comp _).trans (rightArr_nil hP X').symm)
  · rw [Grothendieck.comp_base, hb, toTotal_base]
    exact Prod.ext SegalGamma.ofFun_insert_comp.2.1 (Category.comp_id _)
  · rw [Grothendieck.comp_base, hb, toTotal_base]
    exact Prod.ext SegalGamma.ofFun_insert_comp.2.1 (Category.comp_id _)
  · refine hom_ext_entries hP (X := pair ((nil P n).total hP) (X'.total hP)) ?_ fun a => ?_
    · exact (congrArg₂ (· ≫ ·) (congrArg Prod.snd (hb _)) (isFull_pairArr hP _ _ _ _).2).trans
        (congrArg₂ (· ≫ ·) (congrArg Prod.snd (vert_base f)) (congrArg Prod.snd (hb _))).symm
    · rw [Category.assoc, pairArr_proj, ← Category.assoc, hp, Category.assoc, hp]
      refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
      · refine (congrArg (_ ≫ ·) (vert_id _)).trans ((Category.comp_id _).trans ?_)
        refine Eq.trans (congrArg (· ≫ (nil P n).toTotal hP) (hom_nil_ext hP ?_))
          (Category.assoc _ _ _)
        exact (congrArg Prod.snd (toNil_base hP _)).trans (comp_base_snd
          (congrArg Prod.snd (vert_base f)) (congrArg Prod.snd (toNil_base hP _))).symm
      · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The empty identity after an arrow. -/
theorem tenHom_nil {X X' : Fam P n} (f : X.total hP ⟶ X'.total hP) :
    (⟨_, _, tenHom hP f (𝟙 ((nil P n).total hP))⟩ : Mor hP n) = ⟨X, X', f⟩ := by
  have hr : ∀ W : Fam P n, IsFull hP (leftArr hP W (nil P n)) (𝟙 n) := fun W => by
    rw [leftArr_nil]
    exact isFull_eqToHom hP (append_nil W)
  have hb : ∀ z, (pairNil hP z).base = hom₂ (SegalGamma.ofFun fun _ => 1) (𝟙 n) := fun z =>
    toLift_base hP (X := pair z ((nil P n).total hP)) _ _ _
  have hp : ∀ z a, pairNil hP z ≫ (pair z ((nil P n).total hP)).proj hP a =
      Fin.cases (motive := fun a => pt P 1 n z ⟶
          pt P 1 n ((pair z ((nil P n).total hP)).obj a))
        (𝟙 _) (Fin.cases (toNil hP z ≫ (nil P n).toTotal hP) fun i => i.elim0) a := fun z a =>
    toLift_proj hP (X := pair z ((nil P n).total hP)) _ _ _ a
  have hm : ∀ W : Fam P n, mergeArr hP W (nil P n) =
      (leftArr hP W (nil P n) ≫ W.toTotal hP) ≫ pairNil hP (W.total hP) := fun W => by
    refine hom_ext_entries hP (X := pair (W.total hP) ((nil P n).total hP)) ?_ fun a => ?_
    · exact (isFull_mergeArr hP W _).2.trans (comp_base_snd
        (comp_base_snd (hr W).2 (congrArg Prod.snd (toTotal_base hP W)))
        (congrArg Prod.snd (hb _))).symm
    · rw [mergeArr_proj, Category.assoc (leftArr hP W (nil P n) ≫ W.toTotal hP), hp]
      refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
      · exact (Category.comp_id _).symm
      · refine Eq.trans (congrArg (· ≫ (nil P n).toTotal hP) (hom_nil_ext hP ?_))
          (Category.assoc _ _ _)
        exact (congrArg Prod.snd (rightArr_base hP W _)).trans (comp_base_snd
          (comp_base_snd (hr W).2 (congrArg Prod.snd (toTotal_base hP W)))
          (congrArg Prod.snd (toNil_base hP (W.total hP)))).symm
  have sq := isSquare_tenHom_of_section hP (hr X) (hr X') (isCocart_leftArr hP X' _)
    f (𝟙 _) f (pairNil hP _) (pairNil hP _) ?_ ?_ (hm X) (hm X') ?_
  · exact Mor.ext_of_isSquare hP (f := ⟨_, _, tenHom hP f (𝟙 ((nil P n).total hP))⟩)
      (g := ⟨X, X', f⟩) (isCocart_id _) (isSquare_self hP _) sq (append_nil X) (append_nil X')
      ((Category.id_comp _).trans (leftArr_nil hP X).symm)
      ((Category.id_comp _).trans (leftArr_nil hP X').symm)
  · rw [Grothendieck.comp_base, hb, toTotal_base]
    exact Prod.ext SegalGamma.ofFun_insert_comp.2.2 (Category.comp_id _)
  · rw [Grothendieck.comp_base, hb, toTotal_base]
    exact Prod.ext SegalGamma.ofFun_insert_comp.2.2 (Category.comp_id _)
  · refine hom_ext_entries hP (X := pair (X'.total hP) ((nil P n).total hP)) ?_ fun a => ?_
    · exact (congrArg₂ (· ≫ ·) (congrArg Prod.snd (hb _)) (isFull_pairArr hP _ _ _ _).2).trans
        (congrArg₂ (· ≫ ·) (congrArg Prod.snd (vert_base f)) (congrArg Prod.snd (hb _))).symm
    · rw [Category.assoc, pairArr_proj, ← Category.assoc, hp, Category.assoc, hp]
      refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) a
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
      · refine (congrArg (_ ≫ ·) (vert_id _)).trans ((Category.comp_id _).trans ?_)
        refine Eq.trans (congrArg (· ≫ (nil P n).toTotal hP) (hom_nil_ext hP ?_))
          (Category.assoc _ _ _)
        exact (congrArg Prod.snd (toNil_base hP _)).trans (comp_base_snd
          (congrArg Prod.snd (vert_base f)) (congrArg Prod.snd (toNil_base hP _))).symm

end Unit

end Fam

end HigherCat.GammaFibred
