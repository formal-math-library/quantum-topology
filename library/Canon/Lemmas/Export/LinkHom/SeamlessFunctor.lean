/-
Cobordisms modulo the local relations in the category of disoriented cobordisms.
-/
import Canon.BarNatan.CobordismDegree
import Canon.Lemmas.BarNatan.DottedLocal
import Canon.Lemmas.ClarkMorrisonWalker.ClosedSpan
import Canon.Lemmas.Export.LinkHom.Seamless

/-!
# Cobordisms modulo relations as seamless surfaces

Reading a dotted cobordism between smoothings without boundary points as a surface without seams
respects the four relations of dotted cobordisms, in the category of disoriented cobordisms over
every ring and every parameter.  With the functor that regards a cobordism as one without dots
this gives an additive functor on cobordisms modulo `S`, `T` and `4Tu`.

## Main definitions

* `Export.LinkHom.seamlessDotl R ω : Cob3Dotl R 0 ⥤ DisCob R ω`.
* `Export.LinkHom.seamlessCob R ω : Cob3l 0 ⥤ DisCob R ω`.

## Main results

* `Export.LinkHom.seamlessCob_map_homMk`: the class of a cobordism goes to that of its surface
  without seams.
* `Export.LinkHom.eulerChar_seamlessSurface`, `degree_seamlessSurface`.
-/

noncomputable section

open scoped Classical

namespace Export.LinkHom

open CategoryTheory BarNatan ClarkMorrisonWalker DisorientedSurface Sum

variable {O O' O'' : Smoothing 0}

/-! ### Euler characteristics -/

/-- The Euler characteristics of the regions add up to that of the cobordism. -/
theorem eulerChar_seamlessSurface (C : Cobordism O O') :
    (seamlessSurface (DottedCobordism.ofCobordism C)).eulerChar = C.eulerChar := by
  have : IsEmpty {m : EndMark (circles O) (circles O') // m.isEntry = true} :=
    ⟨fun m => isEmptyElim m.1⟩
  let _ : Fintype (seamlessSurface (DottedCobordism.ofCobordism C)).Region :=
    (inferInstance : Fintype (Quotient C.rel ⊕
      (DottedCobordism.ofCobordism C).closed.ToType))
  rw [DisorientedSurface.eulerChar, Nat.card_of_isEmpty, Nat.cast_zero, sub_zero,
    finsum_eq_sum_of_fintype, Cobordism.eulerChar]
  refine (Fintype.sum_sum_type (α₁ := Quotient C.rel)
    (α₂ := (DottedCobordism.ofCobordism C).closed.ToType) _).trans ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · refine ((Finset.sum_congr rfl fun q _ => (if_pos trivial).symm).trans
      (sum_ite_quotient C (fun _ => True)
        (fun q => componentEuler (DottedCobordism.ofCobordism C) q)
        (fun K => 2 - 2 * ((K.sup C.genus : ℕ) : ℤ) - circleCount O O' K) fun x => ?_)).trans ?_
    · show _ = partWeight O O' (C.genus x) (C.cls x)
      rw [Cobordism.sup_genus_cls]
      simp [partWeight, pointCount]
    · rw [Finset.filter_true_of_mem fun _ _ => trivial]
  · refine (congrArg Multiset.sum
      (Multiset.map_univ (m := (DottedCobordism.ofCobordism C).closed)
        fun c => 2 - 2 * (c.1 : ℤ))).trans ?_
    show ((C.closed.map fun g => (g, 0)).map _).sum = _
    rw [Multiset.map_map]
    rfl

/-- **The surface of a cobordism has the degree of the cobordism.** -/
theorem degree_seamlessSurface (C : Cobordism O O') :
    (seamlessSurface (DottedCobordism.ofCobordism C)).degree = C.deg := by
  have h0 : ∀ r, ((seamlessSurface (DottedCobordism.ofCobordism C)).dots r : ℤ) = 0 := by
    rintro (q | c)
    · induction q using Quotient.inductionOn with
      | _ x => rfl
    · have hc : c.1 ∈ C.closed.map fun g => (g, 0) := Multiset.coe_mem
      obtain ⟨g, -, hg⟩ := Multiset.mem_map.1 hc
      show ((c.1.2 : ℕ) : ℤ) = 0
      rw [← hg]
      rfl
  rw [DisorientedSurface.degree, finsum_eq_zero_of_forall_eq_zero h0, mul_zero, sub_zero,
    eulerChar_seamlessSurface, Cobordism.deg]
  simp

/-! ### The functor on dotted cobordisms -/

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The class of the surface without seams of a dotted cobordism. -/
def seamlessClass (C : DottedCobordism O O') :
    (DisCob.of (circles O) : DisCob R ω) ⟶ DisCob.of (circles O') :=
  DisCob.ofSurface (seamlessSurface C)

/-- The class of the product cobordism is the identity. -/
theorem seamlessClass_id (O : Smoothing 0) :
    seamlessClass R ω (DottedCobordism.id O) = 𝟙 _ := by
  rw [← DisCob.ofSurface_product]
  exact congrArg DisCob.ofCobordism
    (Quotient.sound (isHomeomorphic_seamlessSurface_id O).symm)

/-- The class of a cobordism placed atop another is the composite. -/
theorem seamlessClass_comp (C : DottedCobordism O O') (C' : DottedCobordism O' O'') :
    seamlessClass R ω C ≫ seamlessClass R ω C' = seamlessClass R ω (C.comp C') :=
  SplitSlide.ofSurface_comp (isHomeomorphic_seamlessSurface_comp C C')

/-- A formal combination of dotted cobordisms as the combination of the classes of their
surfaces without seams. -/
def seamlessLinear {X Y : Free R (Cob3Dot 0)} :
    (X ⟶ Y) →ₗ[R] ((DisCob.of (circles (Cob3Dot.smoothing X)) : DisCob R ω) ⟶
      DisCob.of (circles (Cob3Dot.smoothing Y))) :=
  Finsupp.linearCombination R fun C => seamlessClass R ω C

/-- A single dotted cobordism with a coefficient goes to the multiple of its class. -/
theorem seamlessLinear_single {X Y : Free R (Cob3Dot 0)}
    (C : DottedCobordism (Cob3Dot.smoothing X) (Cob3Dot.smoothing Y)) (r : R) :
    seamlessLinear R ω (Finsupp.single C r : X ⟶ Y) = r • seamlessClass R ω C :=
  Finsupp.linearCombination_single R _ _

/-- Formal combinations of dotted cobordisms between circles as disoriented cobordisms without
seams. -/
def seamlessFree : Free R (Cob3Dot 0) ⥤ DisCob R ω where
  obj X := DisCob.of (circles (Cob3Dot.smoothing X))
  map f := seamlessLinear R ω f
  map_id X := by
    refine (Finsupp.linearCombination_single R _ _).trans ?_
    rw [one_smul]
    exact seamlessClass_id R ω _
  map_comp {X Y Z} f g := by
    induction f using Finsupp.induction_linear with
    | zero => rw [Limits.zero_comp, map_zero, map_zero, Limits.zero_comp]
    | add f₁ f₂ h₁ h₂ => rw [Preadditive.add_comp, map_add, map_add, h₁, h₂, Preadditive.add_comp]
    | single C r =>
      induction g using Finsupp.induction_linear with
      | zero => rw [Limits.comp_zero, map_zero, map_zero, Limits.comp_zero]
      | add g₁ g₂ h₁ h₂ =>
        rw [Preadditive.comp_add, map_add, map_add, h₁, h₂, Preadditive.comp_add]
      | single C' r' =>
        refine (congrArg (seamlessLinear R ω)
          (Free.single_comp_single R (Cob3Dot 0) C C' r r')).trans ?_
        refine (seamlessLinear_single R ω (X := X) (Y := Z) _ _).trans
          (Eq.trans ?_ (congrArg₂ (· ≫ ·) (seamlessLinear_single R ω C r).symm
            (seamlessLinear_single R ω C' r').symm))
        refine Eq.trans ?_ ((Linear.smul_comp _ _ _ r _ _).trans
          (congrArg (r • ·) (Linear.comp_smul _ _ _ _ r' _))).symm
        rw [smul_smul]
        exact congrArg _ (seamlessClass_comp R ω _ _).symm

instance seamlessFree_additive : (seamlessFree R ω).Additive where
  map_add {_ _ f g} := map_add (seamlessLinear R ω) f g

/-- The linear functor sends a dotted cobordism to the class of its surface. -/
theorem seamlessFree_map_freeMk (C : DottedCobordism O O') :
    (seamlessFree R ω).map (Cob3Dot.freeMk R C) = seamlessClass R ω C :=
  (seamlessLinear_single R ω (X := Cob3Dot.freeOf R O) (Y := Cob3Dot.freeOf R O') C 1).trans
    (one_smul R (seamlessClass R ω C))

/-- A closed sphere without dots kills the surface. -/
theorem seamlessClass_eq_zero_of_sphere (C : DottedCobordism O O') (h : (0, 0) ∈ C.closed) :
    seamlessClass R ω C = 0 := by
  let c₀ : C.closed.ToType := ⟨(0, 0), ⟨0, Multiset.count_pos.2 h⟩⟩
  exact ofSurface_eq_zero_of_sphere (seamlessSurface C) (inr c₀) (fun _ => inl_ne_inr) rfl rfl

/-- A component with two dots kills the surface. -/
theorem seamlessClass_eq_zero_of_two_dots (C : DottedCobordism O O')
    (h : (∃ p, 1 < C.dots p) ∨ ∃ c ∈ C.closed, 1 < c.2) : seamlessClass R ω C = 0 := by
  rcases h with ⟨p, hp⟩ | ⟨c, hc, hc2⟩
  · exact ofSurface_eq_zero_of_two_le_dots (seamlessSurface C) (inl (Quotient.mk _ p)) hp
  · exact ofSurface_eq_zero_of_two_le_dots (seamlessSurface C)
      (inr ⟨c, ⟨0, Multiset.count_pos.2 hc⟩⟩) hc2

/-- A closed sphere with one dot may be removed. -/
theorem seamlessClass_addClosed (C : DottedCobordism O O') :
    seamlessClass R ω (C.addClosed 0 1) = seamlessClass R ω C := by
  let M := seamlessSurface (C.addClosed 0 1)
  let c₀ : (C.addClosed 0 1).closed.ToType :=
    ⟨(0, 1), ⟨0, Multiset.count_pos.2 (Multiset.mem_cons_self _ _)⟩⟩
  refine (ofSurface_eq_erase_of_dottedSphere M (inr c₀) (fun _ => inl_ne_inr) rfl rfl).trans ?_
  refine congrArg DisCob.ofCobordism (Quotient.sound ?_)
  let Y := M.eraseRegion (inr c₀) fun _ => inl_ne_inr
  have : IsEmpty Y.Seam := inferInstanceAs (IsEmpty PEmpty)
  let free : {c // c ≠ c₀} → Y.Region := fun c =>
    ⟨inr c.1, fun e => c.2 (inr_injective e)⟩
  have hport : ∀ x, (portRegion Y x).1 = inl (Quotient.mk _ x) :=
    portRegion_seamlessSurface (C.addClosed 0 1)
  refine isHomeomorphic_seamlessSurface C Y free
    (fun a b e => Subtype.ext (inr_injective (congrArg Subtype.val e)))
    (fun a x e => inl_ne_inr ((hport x).symm.trans (congrArg Subtype.val e))) ?_ (fun x y => ?_)
    (fun x => ?_) (fun x => ?_) ?_
  · rintro ⟨q | c, hr⟩
    · induction q using Quotient.inductionOn with
      | _ x => exact .inl ⟨x, Subtype.ext (hport x)⟩
    · exact .inr ⟨⟨c, fun e => hr (congrArg inr e)⟩, rfl⟩
  · exact ⟨fun e => Quotient.exact (inl_injective
      ((hport x).symm.trans ((congrArg Subtype.val e).trans (hport y)))),
      fun e => Subtype.ext ((hport x).trans
        ((congrArg inl (Quotient.sound e)).trans (hport y).symm))⟩
  · show M.euler (portRegion Y x).1 = _
    rw [hport]; rfl
  · show M.dots (portRegion Y x).1 = _
    rw [hport]; rfl
  · let f : (C.addClosed 0 1).closed.ToType → ℤ × ℕ := fun c => (2 - 2 * (c.1.1 : ℤ), c.1.2)
    show (Finset.univ : Finset {c // c ≠ c₀}).val.map (fun a => f a.1) = _
    have h1 : (Finset.univ : Finset {c // c ≠ c₀}).map (Function.Embedding.subtype _) =
        Finset.univ.erase c₀ := by
      ext c; simp
    rw [show (Finset.univ : Finset {c // c ≠ c₀}).val.map (fun a => f a.1) =
      (Finset.univ.erase c₀).val.map f from by
        rw [← h1, Finset.map_val, Multiset.map_map]; rfl]
    apply (Multiset.cons_inj_right (f c₀)).1
    rw [← Multiset.map_cons f, Finset.erase_val, Multiset.cons_erase (Finset.mem_univ_val c₀)]
    exact (Multiset.map_univ (m := (C.addClosed 0 1).closed)
      fun c => (2 - 2 * (c.1 : ℤ), c.2)).trans (Multiset.map_cons _ _ _)

/-- Two ports joined by a tube lie on one disk or curtain, or are two of the new loops. -/
theorem neck_rel_cases (O : Smoothing 0) {p q : Port O (O.addLoops 2)}
    (h : (Cobordism.neckOn O).rel.r p q) :
    (Cobordism.disksOn O fun _ : Fin 2 => 0).rel.r p q ∨
      ((∃ i, Cobordism.capLabel O id p = inr (inr i)) ∧
        ∃ i, Cobordism.capLabel O id q = inr (inr i)) := by
  change Cobordism.capLabel O (fun _ : Fin 2 => 0) p = Cobordism.capLabel O (fun _ => 0) q at h
  show Cobordism.capLabel O id p = Cobordism.capLabel O id q ∨ _
  rcases Cobordism.capPort_cases p with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases Cobordism.capPort_cases q with ⟨i', rfl⟩ | ⟨l', rfl⟩ | ⟨l', rfl⟩ | ⟨j', rfl⟩ <;>
    first
      | exact i.elim0
      | exact i'.elim0
      | (simp only [Cobordism.capLabel_inr_inl, Cobordism.capLabel_oldLoop,
          Cobordism.capLabel_newLoop, inr.injEq, inl.injEq, reduceCtorEq] at h ⊢ <;>
         first
           | exact Or.inl h
           | exact Or.inr ⟨⟨_, rfl⟩, _, rfl⟩)

/-- **A tube is the sum of its two cuttings**, each with a dot on one of the disks. -/
theorem seamlessClass_neck (O : Smoothing 0) :
    seamlessClass R ω (DottedCobordism.neck O) =
      seamlessClass R ω (DottedCobordism.caps O ![1, 0]) +
        seamlessClass R ω (DottedCobordism.caps O ![0, 1]) := by
  let K := DottedCobordism.caps O fun _ : Fin 2 => 0
  let X := seamlessSurface K
  let M := seamlessSurface (DottedCobordism.neck O)
  let new : Fin 2 → Port O (O.addLoops 2) := fun i => inr (inr (O.newLoop i))
  let a : X.Region := inl (Quotient.mk _ (new 0))
  let b : X.Region := inl (Quotient.mk _ (new 1))
  have hK0 : IsEmpty K.closed.ToType := inferInstanceAs (IsEmpty (0 : Multiset (ℕ × ℕ)))
  have hM0 : IsEmpty (DottedCobordism.neck O).closed.ToType :=
    inferInstanceAs (IsEmpty (0 : Multiset (ℕ × ℕ)))
  let _ : Fintype X.Region := (inferInstance : Fintype (Quotient K.rel ⊕ K.closed.ToType))
  let κ : X.Region → M.Region := Sum.elim
    (fun q => inl (Quotient.map id (fun p p' (e : Cobordism.capLabel O id p =
      Cobordism.capLabel O id p') => show Cobordism.capLabel O (fun _ : Fin 2 => 0) p =
        Cobordism.capLabel O (fun _ => 0) p' by
      rcases Cobordism.capPort_cases p with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;>
        rcases Cobordism.capPort_cases p' with ⟨i', rfl⟩ | ⟨l', rfl⟩ | ⟨l', rfl⟩ | ⟨j', rfl⟩ <;>
        first
          | exact i.elim0
          | exact i'.elim0
          | (simp at e ⊢ <;> exact e)) q))
    isEmptyElim
  let κ' : M.Region → X.Region :=
    Sum.elim (fun q => inl (Quotient.mk _ (id q.out))) isEmptyElim
  have hκκ' : ∀ r, κ (κ' r) = r := by
    rintro (q | c)
    · exact congrArg inl q.out_eq
    · exact isEmptyElim c
  have hab : κ a = κ b := congrArg inl (Quotient.sound rfl)
  have hnew : ∀ p i, Cobordism.capLabel O id p = inr (inr i) →
      (inl (Quotient.mk _ p) : X.Region) = a ∨ (inl (Quotient.mk _ p) : X.Region) = b := by
    intro p i hi
    have e : (inl (Quotient.mk _ p) : X.Region) = inl (Quotient.mk _ (new i)) :=
      congrArg inl (Quotient.sound hi)
    fin_cases i
    exacts [.inl e, .inr e]
  have hfib : ∀ x, κ' (κ x) = x ∨ ((x = a ∨ x = b) ∧ (κ' (κ x) = a ∨ κ' (κ x) = b)) := by
    rintro (q | c)
    · induction q using Quotient.inductionOn with
      | _ p =>
        rcases neck_rel_cases O (Quotient.mk_out (s := (DottedCobordism.neck O).rel) p) with
          h | ⟨⟨i, hi⟩, j, hj⟩
        · exact .inl (congrArg inl (Quotient.sound h))
        · exact .inr ⟨hnew _ j hj, hnew _ i hi⟩
    · exact isEmptyElim c
  have hne : a ≠ b := fun e => by
    have h : Cobordism.capLabel O id (new 0) = Cobordism.capLabel O id (new 1) :=
      Quotient.exact (inl_injective e)
    simp [new] at h
  have hval : ∀ p, ∀ d : Fin 2 → ℕ,
      K.toCobordism.weight p = (if (inl (Quotient.mk _ p) : X.Region) = a then 1 else 0) +
        (if (inl (Quotient.mk _ p) : X.Region) = b then 1 else 0) ∧
      DottedCobordism.capDots O d p =
        (if (inl (Quotient.mk _ p) : X.Region) = a then d 0 else 0) +
          if (inl (Quotient.mk _ p) : X.Region) = b then d 1 else 0 := by
    have hold : ∀ p, ∀ l : O.Loop, Cobordism.capLabel O id p = inr (inl l) →
        (inl (Quotient.mk _ p) : X.Region) ≠ a ∧ (inl (Quotient.mk _ p) : X.Region) ≠ b :=
      fun p l hl => ⟨fun e => by
          have h : Cobordism.capLabel O id p = Cobordism.capLabel O id (new 0) :=
            Quotient.exact (inl_injective e)
          rw [hl] at h; simp [new] at h,
        fun e => by
          have h : Cobordism.capLabel O id p = Cobordism.capLabel O id (new 1) :=
            Quotient.exact (inl_injective e)
          rw [hl] at h; simp [new] at h⟩
    have hw : K.toCobordism = Cobordism.disksOn O fun _ : Fin 2 => 0 :=
      Cobordism.ext' (fun _ _ => Iff.rfl) (fun x => by
        rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;> rfl)
        rfl
    intro p d
    rcases Cobordism.capPort_cases p with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
    · exact i.elim0
    · obtain ⟨h1, h2⟩ := hold (inr (inl l)) l rfl
      rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, hw, Cobordism.weight_capOn_inr_inl]
      exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := hold (inr (inr (O.oldLoop 2 l))) l rfl
      rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, hw, ← Cobordism.weight_congr
        (Cobordism.disksOn O fun _ : Fin 2 => 0) (p := inr (inl l))
        (q := inr (inr (O.oldLoop 2 l))) rfl, Cobordism.weight_capOn_inr_inl]
      exact ⟨rfl, rfl⟩
    · rw [hw, Cobordism.weight_capOn_newLoop]
      have hd : DottedCobordism.capDots O d (inr (inr (O.newLoop j))) = d j := rfl
      rw [hd]
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [if_pos (show (inl (Quotient.mk _ (new 0)) : X.Region) = a from rfl),
          if_neg (show ¬ (inl (Quotient.mk _ (new 0)) : X.Region) = b from hne),
          if_pos (show (inl (Quotient.mk _ (new 0)) : X.Region) = a from rfl),
          if_neg (show ¬ (inl (Quotient.mk _ (new 0)) : X.Region) = b from hne)]
        simp [Finset.filter_eq']
      · rw [if_neg (show ¬ (inl (Quotient.mk _ (new 1)) : X.Region) = a from hne.symm),
          if_pos (show (inl (Quotient.mk _ (new 1)) : X.Region) = b from rfl),
          if_neg (show ¬ (inl (Quotient.mk _ (new 1)) : X.Region) = a from hne.symm),
          if_pos (show (inl (Quotient.mk _ (new 1)) : X.Region) = b from rfl)]
        simp [Finset.filter_eq']
  have hneck : ∀ r, M.euler r = 0 ∧ M.dots r = 0 := by
    rintro (q | c)
    · induction q using Quotient.inductionOn with
      | _ p =>
        refine ⟨?_, rfl⟩
        have h := Cobordism.sum_partWeight_neckOn O ((Cobordism.neckOn O).cls p)
        rw [Cobordism.sum_partWeight_cls] at h
        exact h
    · exact isEmptyElim c
  have hcut : seamlessClass R ω (DottedCobordism.neck O) =
      DisCob.ofSurface (X.addDot a) + DisCob.ofSurface (X.addDot b) := by
    refine ofSurface_neck (X := X) (M := M) a b (Equiv.refl _) (fun m => isEmptyElim m) κ κ'
      hκκ' (fun p => ?_) hab hfib (fun r => ?_) fun r => ?_
    · rcases p with l | l | ⟨z, i⟩
      exacts [rfl, rfl, z.elim]
    · rw [(hneck r).1]
      have hx : ∀ x, (if κ x = r then X.euler x else 0) =
          (if x = a then (if κ a = r then (1 : ℤ) else 0) else 0) +
            if x = b then (if κ b = r then 1 else 0) else 0 := by
        rintro (q | c)
        · induction q using Quotient.inductionOn with
          | _ p =>
            have he : X.euler (inl (Quotient.mk _ p)) = _ := (hval p 0).1
            rw [he]
            split_ifs <;> simp_all
        · exact isEmptyElim c
      simp only [hx, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← hab]
      split_ifs <;> norm_num
    · rw [(hneck r).2]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      rcases x with q | c
      · induction q using Quotient.inductionOn with
        | _ p =>
          show (if _ then DottedCobordism.capDots O (fun _ => 0) p else 0) = 0
          rw [(hval p fun _ => 0).2]
          simp
      · exact isEmptyElim c
  have hdot : ∀ (c : X.Region) (d : Fin 2 → ℕ),
      (∀ p, (if (inl (Quotient.mk _ p) : X.Region) = c then 1 else 0) =
        DottedCobordism.capDots O d p) →
      (DisCob.ofSurface (X.addDot c) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
        seamlessClass R ω (DottedCobordism.caps O d) := by
    intro c d hd
    refine congrArg DisCob.ofCobordism (Quotient.sound ?_)
    have : IsEmpty (X.addDot c).Seam := inferInstanceAs (IsEmpty PEmpty)
    have hport : ∀ x, portRegion (X.addDot c) x = inl (Quotient.mk _ x) :=
      portRegion_seamlessSurface K
    refine isHomeomorphic_seamlessSurface (DottedCobordism.caps O d) (X.addDot c) (F := PEmpty)
      PEmpty.elim (fun e => e.elim) (fun e => e.elim) ?_ (fun x y => ?_) (fun x => ?_)
      (fun x => ?_) rfl
    · rintro (q | e)
      · induction q using Quotient.inductionOn with
        | _ x => exact .inl ⟨x, hport x⟩
      · exact isEmptyElim e
    · exact ⟨fun e => Quotient.exact (inl_injective ((hport x).symm.trans (e.trans (hport y)))),
        fun e => (hport x).trans ((congrArg inl (Quotient.sound e)).trans (hport y).symm)⟩
    · rw [hport]; rfl
    · rw [hport]
      refine Eq.trans (congrArg (K.dots x + ·) ?_) ((congrArg (· + DottedCobordism.capDots O d x)
        (((hval x fun _ => 0).2).trans (by simp) : K.dots x = 0)).trans (zero_add _))
      rw [← hd x]; split_ifs <;> rfl
  rw [hcut, hdot a ![1, 0] fun p => by rw [(hval p ![1, 0]).2]; simp,
    hdot b ![0, 1] fun p => by rw [(hval p ![0, 1]).2]; simp]

/-- The linear functor vanishes on the combinations that the relations set to zero. -/
theorem seamlessFree_eq_zero {x : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O'}
    (hx : x ∈ dottedGen R O O') : (seamlessFree R ω).map x = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨C, hC, rfl⟩ | ⟨D, rfl⟩
  · exact (seamlessFree_map_freeMk R ω C).trans (seamlessClass_eq_zero_of_sphere R ω C hC)
  · simp only [Functor.map_sub, seamlessFree_map_freeMk, seamlessClass_addClosed]
    exact sub_self _
  · exact (seamlessFree_map_freeMk R ω C).trans (seamlessClass_eq_zero_of_two_dots R ω C hC)
  · simp only [Functor.map_sub, seamlessFree_map_freeMk, ← seamlessClass_comp,
      seamlessClass_neck, Preadditive.add_comp]
    erw [add_sub_cancel_left]
    exact sub_self _

/-- Combinations related by the local relations have one image. -/
theorem seamlessFree_eq {X Y : Free R (Cob3Dot 0)} (f g : X ⟶ Y)
    (h : dottedRel R 0 f g) :
    (seamlessFree R ω).map f = (seamlessFree R ω).map g := by
  rw [← sub_eq_zero, ← Functor.map_sub]
  refine AddSubgroup.closure_induction
    (p := fun y _ => (seamlessFree R ω).map y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨P, P', a, x, b, hx, rfl⟩
    rw [Functor.map_comp, Functor.map_comp, seamlessFree_eq_zero R ω hx, Limits.zero_comp,
      Limits.comp_zero]
  · exact Functor.map_zero _ _ _
  · intro y z _ _ hy hz
    rw [Functor.map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [Functor.map_neg, hy, neg_zero]

/-- **Dotted cobordisms modulo their relations as disoriented cobordisms without seams.** -/
def seamlessDotl : Cob3Dotl R 0 ⥤ DisCob R ω :=
  CategoryTheory.Quotient.lift (dottedRel R 0) (seamlessFree R ω)
    fun _ _ f g h => seamlessFree_eq R ω f g h

/-- The class of a dotted cobordism goes to that of its surface without seams. -/
theorem seamlessDotl_map_homMk (C : DottedCobordism O O') :
    (seamlessDotl R ω).map (Cob3Dotl.homMk R C) = seamlessClass R ω C :=
  seamlessFree_map_freeMk R ω C

instance seamlessDotl_additive : (seamlessDotl R ω).Additive :=
  have : (CategoryTheory.Quotient.functor (dottedRel R 0) ⋙ seamlessDotl R ω).Additive :=
    { map_add := fun {_ _ f g} =>
        (seamlessFree R ω).map_add (f := f) (g := g) }
  Functor.additive_of_full_essSurj_comp (CategoryTheory.Quotient.functor (dottedRel R 0))
    (seamlessDotl R ω)

/-- **Cobordisms modulo `S`, `T` and `4Tu` as disoriented cobordisms without seams.** -/
def seamlessCob : Cob3l 0 ⥤ DisCob R ω :=
  Cob3l.toDotted R 0 ⋙ seamlessDotl R ω

instance seamlessCob_additive : (seamlessCob R ω).Additive :=
  inferInstanceAs (Cob3l.toDotted R 0 ⋙ seamlessDotl R ω).Additive

/-- The class of a cobordism goes to that of its surface without seams. -/
theorem seamlessCob_map_homMk (C : Cobordism O O') :
    (seamlessCob R ω).map (Cob3l.homMk C) =
      seamlessClass R ω (DottedCobordism.ofCobordism C) :=
  (congrArg (seamlessDotl R ω).map (Cob3l.toDotted_map_homMk R C)).trans
    (seamlessDotl_map_homMk R ω _)

/-- The object of a smoothing is the family of its loops. -/
theorem seamlessCob_obj_of (O : Smoothing 0) :
    (seamlessCob R ω).obj (Cob3l.of O) = DisCob.of (circles O) :=
  rfl

/-- The class of a cobordism goes into the morphisms of its degree. -/
theorem seamlessCob_map_homMk_mem_ofDegree (C : Cobordism O O') :
    (seamlessCob R ω).map (Cob3l.homMk C) ∈
      DisCob.ofDegree R ω C.deg (circles O) (circles O') :=
  Submodule.subset_span ⟨DisorientedCobordism.mk (seamlessSurface (DottedCobordism.ofCobordism C)),
    degree_seamlessSurface C, seamlessCob_map_homMk R ω C⟩

end Export.LinkHom

end
