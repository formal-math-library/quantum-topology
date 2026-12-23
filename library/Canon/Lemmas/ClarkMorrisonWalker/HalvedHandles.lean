/-
With two invertible the local relations are those without dots, a dot being half a handle.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DotReplacement
import Canon.Lemmas.ClarkMorrisonWalker.RegionCutting

/-!
# Halved handles

The relations of Clark, Morrison and Walker without dots are a sphere, a torus less two, the neck
with halved handles and, for the original theory, a closed surface of genus three, together with
the fringe relations.  A dot enters as half a handle on a disc.  With two invertible these span,
put anywhere, what the local relations of the dotted theory span.

## Main definitions and results

* `ClarkMorrisonWalker.HalvedHandles.relations`: those relations.
* `ClarkMorrisonWalker.HalvedHandles.relationSpan_eq`: the two spans are equal.
* `ClarkMorrisonWalker.HalvedHandles.relationRel_iff`: so equality modulo the relations is the same.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker.HalvedHandles

open CategoryTheory Sum LocalPicture DisorientedSurface DeloopBeside DotReplacement

variable {R : Type} [CommRing R] {S T : DisorientedSmoothing}

/-- A disc with a handle. -/
abbrev handleDisc : DisorientedSurface (DisorientedSmoothing.ofCircles Unit)
    DisorientedSmoothing.empty :=
  addHandle disc ()

/-- The discs on two circles, the one on the circle `b` with a handle. -/
abbrev handlePair (b : Bool) : DisorientedSurface (DisorientedSmoothing.ofCircles Bool)
    DisorientedSmoothing.empty :=
  addHandle discPair b

/-- A torus without seams. -/
abbrev torus : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty :=
  addHandle sphere ()

/-- A closed surface of genus three without seams. -/
abbrev genusThree : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty :=
  addHandle (addHandle torus ()) ()

variable [Invertible (2 : R)]

/-- A torus, less twice the empty picture. -/
abbrev torusRelation : LocalCombination R :=
  ⟨DisorientedSmoothing.empty,
    Finsupp.single torus 1 - Finsupp.single (DisorientedSurface.product _) 2⟩

/-- A tube, less half the two pairs of discs with a handle on one. -/
abbrev halvedNeck : LocalCombination R :=
  ⟨DisorientedSmoothing.ofCircles Bool, Finsupp.single tube 1 -
    Finsupp.single (handlePair true) (⅟2 : R) - Finsupp.single (handlePair false) (⅟2 : R)⟩

/-- A disc with a dot, less half a disc with a handle. -/
abbrev dotAsHandle : LocalCombination R :=
  ⟨DisorientedSmoothing.ofCircles Unit,
    Finsupp.single (disc.withDots fun _ => 1) 1 - Finsupp.single handleDisc (⅟2 : R)⟩

/-- The relations without dots, each set to zero: a sphere, a torus less two, the neck with halved
handles, genus three and the three fringe relations; and what a dot is, half a handle, with the
cost `ω⁻²` of carrying it across a seam. -/
def relations (ω : Rˣ) : Set (LocalCombination R) :=
  {⟨DisorientedSmoothing.empty, Finsupp.single sphere 1⟩, torusRelation, halvedNeck,
    ⟨DisorientedSmoothing.empty, Finsupp.single genusThree 1⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc true) 1 - Finsupp.single disc (ω : R)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc false) 1 - Finsupp.single disc ((ω⁻¹ : Rˣ) : R)⟩,
    ⟨fourMarks, Finsupp.single facingSeams 1 - Finsupp.single turnedSeams ((ω⁻¹ : Rˣ) : R)⟩,
    dotAsHandle,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single ((seamDisc true).withDots fun r : Bool => if r then 1 else 0) 1 -
        Finsupp.single ((seamDisc true).withDots fun r : Bool => if r then 0 else 1)
          (((ω⁻¹ : Rˣ) : R) ^ 2)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single ((seamDisc false).withDots fun r : Bool => if r then 0 else 1) 1 -
        Finsupp.single ((seamDisc false).withDots fun r : Bool => if r then 1 else 0)
          (((ω⁻¹ : Rˣ) : R) ^ 2)⟩}

omit [Invertible (2 : R)]

/-- A formal multiple of a surface. -/
theorem finsuppSingle_eq_smul (Y : DisorientedSurface S T) (c : R) :
    (Finsupp.single (DisorientedCobordism.mk Y) c : Free.of R S ⟶ Free.of R T) = c • single Y :=
  ((Finsupp.smul_single c _ 1).trans (by rw [smul_eq_mul, mul_one])).symm

/-- A difference of pictures in a ball, put anywhere. -/
theorem glueRelation_sub (T : DisorientedSmoothing) {M : DisorientedSmoothing}
    (P Q : DisorientedSurface M DisorientedSmoothing.empty) (a : R) :
    glueRelation T (⟨M, Finsupp.single P 1 - Finsupp.single Q a⟩ : LocalCombination R) =
      single (P.insertPicture T) - a • single (Q.insertPicture T) := by
  simp only [glueRelation, DotReplacement.single, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  exact congrArg (_ - ·) (finsuppSingle_eq_smul _ a)

/-- A handle beside a product is a handle on that region of the picture. -/
theorem addHandle_insertPicture {M : DisorientedSmoothing}
    (P : DisorientedSurface M DisorientedSmoothing.empty) (a : P.Region)
    (T : DisorientedSmoothing) :
    (addHandle (P.insertPicture T) (inr a)).IsHomeomorphic ((addHandle P a).insertPicture T) := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun m => rfl, fun p => ?_, fun r => ?_, fun r => rfl⟩
  · rcases p with (c | c) | c | ⟨m | z, b⟩ <;> rfl
  · rcases r with r | r
    · exact (sub_zero _).symm.trans (congrArg (_ - ·) (if_neg (by simp)).symm)
    · exact congrArg (P.euler r - ·) (ite_congr (propext inr_injective.eq_iff.symm)
        (fun _ => rfl) fun _ => rfl)

/-- A dot beside a product is a dot on that region of the picture. -/
theorem addDot_insertPicture {M : DisorientedSmoothing}
    (P : DisorientedSurface M DisorientedSmoothing.empty) (a : P.Region)
    (d : P.Region → ℕ) (hd : ∀ r, d r = P.dots r + if r = a then 1 else 0)
    (T : DisorientedSmoothing) :
    ((P.insertPicture T).addDot (inr a)).IsHomeomorphic ((P.withDots d).insertPicture T) := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun m => rfl, fun p => ?_, fun r => rfl, fun r => ?_⟩
  · rcases p with (c | c) | c | ⟨m | z, b⟩ <;> rfl
  · rcases r with r | r
    · exact (add_zero _).symm.trans (congrArg (_ + ·) (if_neg (by simp)).symm)
    · exact (hd r).trans (congrArg (P.dots r + ·) (ite_congr (propext inr_injective.eq_iff.symm)
        (fun _ => rfl) fun _ => rfl))

/-- A handle and a dot can be put in either order. -/
theorem addHandle_addDot (X : DisorientedSurface S T) (a : X.Region) :
    (addHandle (X.addDot a) a).IsHomeomorphic ((addHandle X a).addDot a) :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl,
    fun p => by rcases p with c | c | z <;> rfl, fun _ => rfl, fun _ => rfl⟩

/-- Formal surfaces of homeomorphic surfaces are equal. -/
theorem single_congr {X Y : DisorientedSurface S T} (h : X.IsHomeomorphic Y) :
    (single X : Free.of R S ⟶ Free.of R T) = single Y :=
  congrArg (Finsupp.single · (1 : R)) (Quotient.sound h)

variable [Invertible (2 : R)]

/-- A disc is cut out of a region: closed by a disc with a dot it gives a dot more on the region,
closed by a disc with a handle a handle more. -/
theorem exists_discCut (X : DisorientedSurface S T) (a : X.Region) :
    ∃ f : DisorientedSurface S (withCircle T),
      (f.comp ((disc.withDots fun _ => 1).insertPicture T)).IsHomeomorphic (X.addDot a) ∧
        (f.comp (handleDisc.insertPicture T)).IsHomeomorphic (addHandle X a) := by
  let _ : Fintype X.Region := Fintype.ofFinite _
  let ρ : Unit → X.Region := fun _ => a
  have key : ∀ (P : DisorientedSurface (DisorientedSmoothing.ofCircles Unit)
      DisorientedSmoothing.empty) [IsEmpty P.Seam] [Unique P.Region]
      (M : DisorientedSurface S T) (eZ : X.Seam ≃ M.Seam) (eR : X.Region ≃ M.Region),
      (∀ m, eZ (X.seamOf m) = M.seamOf m) →
      (∀ p, eR (X.regionOf p) = M.regionOf (Sum.map id (Sum.map id (Prod.map eZ id)) p)) →
      (∀ x, M.euler (eR x) = X.euler x + if a = x then P.euler default - 1 else 0) →
      (∀ x, M.dots (eR x) = X.dots x + if a = x then P.dots default else 0) →
      ((X.puncture ρ).comp (P.insertPicture T)).IsHomeomorphic M := by
    intro P _ _ M eZ eR hz hp he hd
    refine X.puncture_comp_isHomeomorphic ρ P eZ hz eR eR.symm (fun _ => eR a) eR.apply_symm_apply hp
      (fun _ => rfl) (fun _ => ⟨(), Unique.eq_default _ |>.trans (Unique.default_eq _)⟩)
      (fun x => congrArg (fun y => Quot.mk _ (inl y)) (eR.symm_apply_apply x).symm) (fun r => ?_)
      fun r => ?_
    · obtain ⟨x, rfl⟩ := eR.surjective r
      rw [he, Fintype.sum_unique (ι := P.Region), Finset.sum_eq_single x
        (fun y _ hy => if_neg (eR.injective.ne hy)) (by simp), if_pos rfl,
        show (Nat.card {k // ρ k = x} : ℤ) = if a = x then 1 else 0 from natCard_const_eq a x]
      simp only [eR.injective.eq_iff]
      split_ifs <;> ring
    · obtain ⟨x, rfl⟩ := eR.surjective r
      rw [hd, Fintype.sum_unique (ι := P.Region), Finset.sum_eq_single x
        (fun y _ hy => if_neg (eR.injective.ne hy)) (by simp), if_pos rfl]
      simp only [eR.injective.eq_iff]
  let P₁ := disc.withDots fun _ => 1
  have : IsEmpty P₁.Seam := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty handleDisc.Seam := inferInstanceAs (IsEmpty PEmpty)
  let _ : Unique P₁.Region := (inferInstance : Unique Unit)
  let _ : Unique handleDisc.Region := (inferInstance : Unique Unit)
  refine ⟨X.puncture ρ, key P₁ _ (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
    (fun p => by rcases p with c | c | z <;> rfl) (fun x => ?_) (fun x => ?_),
    key handleDisc _ (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
    (fun p => by rcases p with c | c | z <;> rfl) (fun x => ?_) fun x => ?_⟩
  · show X.euler x = X.euler x + if a = x then (1 : ℤ) - 1 else 0
    simp
  · show X.dots x + (if x = a then 1 else 0) = X.dots x + if a = x then 1 else 0
    simp only [eq_comm (a := a)]
  · show X.euler x - (if x = a then (2 : ℤ) else 0) = _
    have he : handleDisc.euler default = -1 := by simp [handleDisc, addHandle, disc, discs]
    rw [he]
    by_cases h : x = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  · show X.dots x = X.dots x + if a = x then 0 else 0
    simp

section source

variable {H : Set (LocalCombination R)}

/-- Where a dot is half a handle on a disc it is one on every region of every surface. -/
theorem addDot_sub_mem (hd : dotAsHandle ∈ H) (X : DisorientedSurface S T) (a : X.Region) :
    (single (X.addDot a) : Free.of R S ⟶ Free.of R T) - (⅟2 : R) • single (addHandle X a) ∈
      relationSpan H _ _ := by
  obtain ⟨f, h₁, h₂⟩ := exists_discCut X a
  have h := comp_glue_mem (T := T) hd (single f)
  rwa [glueRelation_sub, Preadditive.comp_sub, Linear.comp_smul, single_comp h₁,
    single_comp h₂] at h

/-- A sphere with one dot can be left out. -/
theorem dottedSphere_mem (hd : dotAsHandle ∈ H) (ht : torusRelation ∈ H)
    (T : DisorientedSmoothing) :
    glueRelation T (dottedSphere : LocalCombination R) ∈ relationSpan H _ _ := by
  have h₁ := addDot_sub_mem hd (sphere.insertPicture T) (inr ())
  rw [single_congr (addDot_insertPicture sphere () (fun _ => 1) (fun r => by
      cases r; simp [sphere]) T), single_congr (addHandle_insertPicture sphere () T)] at h₁
  have h₂ := comp_glue_mem (T := T) ht (𝟙 _)
  rw [Category.id_comp, glueRelation_sub] at h₂
  rw [glueRelation_sub, one_smul]
  convert add_mem h₁ (Submodule.smul_mem _ (⅟2 : R) h₂) using 1
  rw [smul_sub, smul_smul, invOf_mul_self, one_smul]
  abel

/-- A tube is the sum of the two pairs of discs with one dot. -/
theorem neck_mem (hd : dotAsHandle ∈ H) (ht : halvedNeck ∈ H) (T : DisorientedSmoothing) :
    glueRelation T (neck : LocalCombination R) ∈ relationSpan H _ _ := by
  have h₁ := addDot_sub_mem hd (discPair.insertPicture T) (inr true)
  rw [single_congr (addDot_insertPicture discPair true
      (fun r : Bool => if r then 1 else 0) (fun r => by cases r <;> simp [discPair, discs]) T),
    single_congr (addHandle_insertPicture discPair true T)] at h₁
  have h₂ := addDot_sub_mem hd (discPair.insertPicture T) (inr false)
  rw [single_congr (addDot_insertPicture discPair false
      (fun r : Bool => if r then 0 else 1) (fun r => by cases r <;> simp [discPair, discs]) T),
    single_congr (addHandle_insertPicture discPair false T)] at h₂
  have h₃ := comp_glue_mem (T := T) ht (𝟙 _)
  have e : ∀ (A B : DisorientedSurface (DisorientedSmoothing.ofCircles Bool)
      DisorientedSmoothing.empty) (c : R),
      glueRelation T (⟨_, Finsupp.single tube 1 - Finsupp.single A c - Finsupp.single B c⟩ :
          LocalCombination R) =
        single (tube.insertPicture T) - c • single (A.insertPicture T) -
          c • single (B.insertPicture T) := fun A B c => by
    simp only [glueRelation, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
    exact congrArg₂ (· - ·) (congrArg (_ - ·) (finsuppSingle_eq_smul _ c))
      (finsuppSingle_eq_smul _ c)
  rw [Category.id_comp, e] at h₃
  rw [e, one_smul, one_smul]
  convert sub_mem (sub_mem h₃ h₁) h₂ using 1
  abel

/-- A closed surface of genus three beside a product is a sphere there with three handles. -/
theorem exists_genusThreeCut (T : DisorientedSmoothing) :
    ∃ f : DisorientedSurface T (T.disjointUnion DisorientedSmoothing.empty),
      (f.comp (genusThree.insertPicture T)).IsHomeomorphic (addHandle (addHandle (addHandle
        ((DisorientedSurface.product T).addSphere 0) none) none) none) := by
  let X := DisorientedSurface.product T
  let ρ : PEmpty → X.Region := PEmpty.elim
  let _ : Fintype X.Region := Fintype.ofFinite _
  let _ : Fintype genusThree.Region := (inferInstance : Fintype Unit)
  let M := addHandle (addHandle (addHandle (X.addSphere 0) none) none) none
  let _ : IsEmpty genusThree.Seam := inferInstanceAs (IsEmpty PEmpty)
  refine ⟨X.puncture ρ, X.puncture_comp_picture ρ genusThree (M := M) id isEmptyElim inl some
    (fun _ => none) (fun r : Option X.Region => r.elim (inr ()) inl) (fun _ => rfl) ?_
    (fun _ => rfl) (fun r => ?_) (fun p => ?_) (fun k => k.elim) (fun z => isEmptyElim z)
    (fun a => ?_) (fun r => ?_) fun r => ?_⟩
  · rintro (z | z)
    exacts [rfl, isEmptyElim z]
  · rcases r with _ | r <;> rfl
  · rcases p with c | c | z <;> rfl
  · rcases a with x | u <;> rfl
  · rcases r with _ | r
    · refine Eq.trans ?_ (congrArg₂ (· + ·) (Finset.sum_eq_zero fun x _ =>
        if_neg (Option.some_ne_none x)) (Fintype.sum_unique (ι := Unit) _)).symm
      simp [M, genusThree, torus, addHandle, addSphere, sphere]
    · refine Eq.trans ?_ (congrArg₂ (· + ·)
        ((Finset.sum_eq_single r (fun x _ hx => if_neg fun e => hx (Option.some_injective _ e))
          (fun h => absurd (Finset.mem_univ r) h)).trans (if_pos rfl))
        (Finset.sum_eq_zero (s := Finset.univ) fun (_ : Unit) _ =>
          if_neg (Option.some_ne_none r).symm)).symm
      simp [M, addHandle, addSphere, ρ]
  · rcases r with _ | r
    · refine Eq.trans ?_ (congrArg₂ (· + ·) (Finset.sum_eq_zero fun x _ =>
        if_neg (Option.some_ne_none x)) (Fintype.sum_unique (ι := Unit) _)).symm
      simp [M, genusThree, torus, addHandle, addSphere, sphere]
    · refine Eq.trans ?_ (congrArg₂ (· + ·)
        ((Finset.sum_eq_single r (fun x _ hx => if_neg fun e => hx (Option.some_injective _ e))
          (fun h => absurd (Finset.mem_univ r) h)).trans (if_pos rfl))
        (Finset.sum_eq_zero (s := Finset.univ) fun (_ : Unit) _ =>
          if_neg (Option.some_ne_none r).symm)).symm
      simp [M, addHandle, addSphere]

/-- A sphere with three dots beside a product vanishes. -/
theorem sphereBeside_three_mem (hd : dotAsHandle ∈ H)
    (h3 : (⟨DisorientedSmoothing.empty, Finsupp.single genusThree 1⟩ : LocalCombination R) ∈ H)
    (T : DisorientedSmoothing) :
    (sphereBeside T 3 : Free.of R T ⟶ _) ∈ relationSpan H _ _ := by
  let X := (DisorientedSurface.product T).addSphere 0
  let a : X.Region := none
  have hM : (single (addHandle (addHandle (addHandle X a) a) a) : Free.of R T ⟶ _) ∈
      relationSpan H _ _ := by
    obtain ⟨f, hf⟩ := exists_genusThreeCut T
    have h := comp_glue_mem (T := T) h3 (single f)
    rwa [show glueRelation T (⟨_, Finsupp.single genusThree 1⟩ : LocalCombination R) =
      single (genusThree.insertPicture T) from Finsupp.mapDomain_single, single_comp hf] at h
  have step : ∀ Y : DisorientedSurface T T, ∀ b : Y.Region,
      (single (addHandle Y b) : Free.of R T ⟶ _) ∈ relationSpan H _ _ →
        (single (Y.addDot b) : Free.of R T ⟶ _) ∈ relationSpan H _ _ := fun Y b hY => by
    simpa using add_mem (addDot_sub_mem hd Y b) (Submodule.smul_mem _ (⅟2 : R) hY)
  have h₁ := step (addHandle (addHandle X a) a) a hM
  rw [← single_congr (addHandle_addDot (addHandle X a) a)] at h₁
  have h₂ := step ((addHandle X a).addDot a) a h₁
  have hc : (((addHandle X a).addDot a).addDot a).IsHomeomorphic
      (addHandle ((X.addDot a).addDot a) a) :=
    ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl,
      fun p => by rcases p with c | c | z <;> rfl, fun _ => rfl, fun _ => rfl⟩
  rw [single_congr hc] at h₂
  have h₃ := step ((X.addDot a).addDot a) a h₂
  have he : (((X.addDot a).addDot a).addDot a).IsHomeomorphic
      ((DisorientedSurface.product T).addSphere 3) := by
    refine ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl,
      fun p => by rcases p with c | c | z <;> rfl, fun r => rfl, fun r => ?_⟩
    rcases r with _ | r
    · simp [X, a, addDot, addSphere, withDots]
      rfl
    · simp [X, a, addDot, addSphere, withDots]
      rfl
  rw [single_congr he] at h₃
  exact h₃

end source

omit [Invertible (2 : R)] in
/-- A combination of class zero vanishes modulo the relations. -/
theorem mem_of_map_eq_zero {ω : Rˣ} {X Y : Free R DisorientedSmoothing} {x : X ⟶ Y}
    (h : (DisCob.classFunctor R ω).map x = 0) : x ∈ relationSpan (localRelations R ω) X Y := by
  have := (CategoryTheory.Quotient.functor_map_eq_iff (relationRel ω) x 0).1
    (h.trans (Functor.map_zero _ _ _).symm)
  simpa [relationRel] using this

omit [Invertible (2 : R)] in
/-- The class of a formal surface. -/
theorem map_single {ω : Rˣ} (Y : DisorientedSurface S T) :
    (DisCob.classFunctor R ω).map (single Y : Free.of R S ⟶ Free.of R T) = DisCob.ofSurface Y :=
  rfl

/-- **With two invertible the local relations span what the relations without dots span**, a dot
being half a handle. -/
theorem relationSpan_eq (ω : Rˣ) (X Y : Free R DisorientedSmoothing) :
    relationSpan (relations ω) X Y = relationSpan (localRelations R ω) X Y := by
  let H := relations ω
  have hd : (dotAsHandle : LocalCombination R) ∈ H := by simp [H, relations]
  have ht : (torusRelation : LocalCombination R) ∈ H := by simp [H, relations]
  have hn : (halvedNeck : LocalCombination R) ∈ H := by simp [H, relations]
  have h3 : (⟨DisorientedSmoothing.empty, Finsupp.single genusThree 1⟩ : LocalCombination R) ∈
      H := by simp [H, relations]
  have self : ∀ r ∈ H, ∀ T, glueRelation T r ∈ relationSpan H _ _ := fun r hr T => by
    simpa using comp_glue_mem (T := T) hr (𝟙 _)
  have self' : ∀ r ∈ localRelations R ω, ∀ T,
      glueRelation T r ∈ relationSpan (localRelations R ω) _ _ := fun r hr T => by
    simpa using comp_glue_mem (T := T) hr (𝟙 _)
  have hmap : ∀ r ∈ localRelations R ω, ∀ T,
      (DisCob.classFunctor R ω).map (glueRelation T r) = 0 := fun r hr T => by
    rw [← Functor.map_zero (DisCob.classFunctor R ω)]
    exact CategoryTheory.Quotient.sound _ (by simpa [relationRel] using self' r hr T)
  have hcongr : ∀ {A B : DisorientedSmoothing} {P Q : DisorientedSurface A B},
      P.IsHomeomorphic Q →
        (DisCob.ofSurface P : (DisCob.of A : DisCob R ω) ⟶ DisCob.of B) = DisCob.ofSurface Q :=
    fun h => congrArg DisCob.ofCobordism (Quotient.sound h)
  have hhandle : ∀ {M : DisorientedSmoothing} (T : DisorientedSmoothing)
      (P : DisorientedSurface M DisorientedSmoothing.empty) (a : P.Region) (d : P.Region → ℕ),
      (∀ r, d r = P.dots r + if r = a then 1 else 0) →
      (DisCob.ofSurface ((addHandle P a).insertPicture T) : (DisCob.of _ : DisCob R ω) ⟶ _) =
        (2 : R) • DisCob.ofSurface ((P.withDots d).insertPicture T) := fun T P a d hdd => by
    have hD := hcongr (addDot_insertPicture P a d hdd T)
    exact (hcongr (addHandle_insertPicture P a T)).symm.trans
      ((ofSurface_addHandle _ _).trans ((congrArg₂ (· + ·) hD hD).trans (two_smul R _).symm))
  have hsmul : ∀ {A B : DisorientedSmoothing} (c : R) (Y : DisorientedSurface A B),
      (DisCob.classFunctor R ω).map (c • (single Y : Free.of R A ⟶ Free.of R B)) =
        c • DisCob.ofSurface Y := fun _ _ => rfl
  refine le_antisymm (relationSpan_le (fun r hr T => ?_) X Y)
    (relationSpan_le (fun r hr T => ?_) X Y)
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact self' _ (Set.mem_insert _ _) T
    · refine mem_of_map_eq_zero ?_
      have h := hmap _ (show (dottedSphere : LocalCombination R) ∈ localRelations R ω by
        simp [localRelations]) T
      rw [glueRelation_sub, one_smul, Functor.map_sub, sub_eq_zero, map_single, map_single] at h
      rw [glueRelation_sub, Functor.map_sub, hsmul, map_single,
        hhandle T sphere () (fun _ => 1) (fun r => by cases r; simp [sphere]), h]
      exact sub_self _
    · refine mem_of_map_eq_zero ?_
      have e : glueRelation T (halvedNeck : LocalCombination R) =
          single (tube.insertPicture T) - (⅟2 : R) • single ((handlePair true).insertPicture T) -
            (⅟2 : R) • single ((handlePair false).insertPicture T) := by
        simp only [glueRelation, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
        exact congrArg₂ (· - ·) (congrArg (_ - ·) (finsuppSingle_eq_smul _ _))
          (finsuppSingle_eq_smul _ _)
      rw [e, Functor.map_sub, Functor.map_sub, hsmul, hsmul, map_single,
        hhandle T discPair true (fun r : Bool => if r then 1 else 0) (fun r => by cases r <;> simp [discPair, discs]),
        hhandle T discPair false (fun r : Bool => if r then 0 else 1) (fun r => by cases r <;> simp [discPair, discs]),
        SplitSlide.tube_insertPicture_eq]
      erw [smul_smul, smul_smul, invOf_mul_self, one_smul, one_smul]
      exact (sub_sub _ _ _).trans (sub_self _)
    · refine mem_of_map_eq_zero ?_
      rw [show glueRelation T (⟨_, Finsupp.single genusThree 1⟩ : LocalCombination R) =
          single (genusThree.insertPicture T) from Finsupp.mapDomain_single, map_single,
        hhandle T (addHandle torus ()) () (fun _ => 1) (fun r => by cases r; simp [torus, sphere, addHandle])]
      have h2 : (DisCob.ofSurface (((addHandle torus ()).withDots fun _ => 1).insertPicture T) :
          (DisCob.of _ : DisCob R ω) ⟶ DisCob.of T) = 0 := by
        rw [show ((addHandle torus ()).withDots fun _ => 1) =
            addHandle (torus.withDots fun _ => 1) () from rfl,
          hhandle T (torus.withDots fun _ => 1) () (fun _ => 2) (fun r => by
            cases r
            split_ifs with hu
            · rfl
            · exact absurd rfl hu),
          ofSurface_eq_zero_of_two_le_dots _ (inr ()) le_rfl, smul_zero]
      rw [h2, smul_zero]
      rfl
    · exact self' _ (by simp [localRelations]) T
    · exact self' _ (by simp [localRelations]) T
    · exact self' _ (by simp [localRelations]) T
    · refine mem_of_map_eq_zero ?_
      rw [glueRelation_sub, Functor.map_sub, hsmul, map_single,
        hhandle T disc () (fun _ => 1) (fun r => by cases r; simp [disc, discs])]
      erw [smul_smul, invOf_mul_self, one_smul]
      exact sub_self _
    · exact self' _ (by simp [localRelations]) T
    · exact self' _ (by simp [localRelations]) T
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact self _ (Set.mem_insert _ _) T
    · exact dottedSphere_mem hd ht T
    · let L : Set (LocalCombination R) := {r | ∀ T, glueRelation T r ∈ relationSpan H _ _}
      have hL : ∀ A B, relationSpan L A B ≤ relationSpan H A B :=
        relationSpan_le fun r hr => hr
      have hs : (dottedSphere : LocalCombination R) ∈ L := dottedSphere_mem hd ht
      have hk : (neck : LocalCombination R) ∈ L := neck_mem hd hn
      show glueRelation T (dots 2 : LocalCombination R) ∈ _
      have h : glueRelation T (dots 2 : LocalCombination R) -
          single (capBeside T 0) ≫ sphereBeside T 3 -
          single (capBeside T 1) ≫ sphereBeside T 2 ∈ relationSpan H _ _ := by
        rw [glueRelation_dots]
        exact hL _ _ (capBeside_sub_mem T hk 2)
      convert add_mem (add_mem h (comp_mem_relationSpan (single (capBeside T 0))
          (sphereBeside_three_mem hd h3 T)))
        (comp_mem_relationSpan (single (capBeside T 1)) (hL _ _ (sphereBeside_two_mem T hs hk)))
        using 1
      abel
    · exact neck_mem hd hn T
    all_goals exact self _ (by simp [H, relations]) T

/-- With two invertible, combinations are **equal modulo the relations** exactly when they are so
modulo those without dots. -/
theorem relationRel_iff {ω : Rˣ} {X Y : Free R DisorientedSmoothing} {f g : X ⟶ Y} :
    relationRel ω f g ↔ f - g ∈ relationSpan (relations ω) X Y := by
  rw [relationSpan_eq, relationRel]

end ClarkMorrisonWalker.HalvedHandles

end
