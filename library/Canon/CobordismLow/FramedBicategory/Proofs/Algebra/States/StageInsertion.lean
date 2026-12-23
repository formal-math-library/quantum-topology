import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.InsertionInterchange
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.NewPair
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.StageMoves
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.WordMembers

/-!
# An old insertion past the new pair

An old inserting layer commutes with the new pair at the head: the old pair slides twice and the
exchanges met on the way cancel by a move of words. The cells involved are members as cells read
on paths, and so is the interchange.

## Main results

* `CobordismLow.HasHeadMoves.mem_coevHeadSlideTwice`: two letters slide past an old insertion.
* `CobordismLow.HasHeadMoves.natIns_ins`: the interchange with the new pair.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {G : List O → List O → Type t}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {P : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}
  {L L' L'' : List O}

variable (hom) in
/-- The reading of a composite on the path put together from two. -/
abbrev readComp {p : Layers G L L'} {q : Layers G L' L''} {U : nest obj L ⟶ nest obj L'}
    {V : nest obj L' ⟶ nest obj L''} (r : U ≅ p.eval obj hom) (r' : V ≅ q.eval obj hom) :
    U ≫ V ≅ (p.append q).eval obj hom :=
  whiskerRightIso r _ ≪≫ whiskerLeftIso _ r' ≪≫ (p.evalAppend obj hom q).symm

variable (hom) in
/-- The reading of a 1-morphism with a letter put in front. -/
abbrev readLift (x : O) {p : Layers G L L'} {U : nest obj L ⟶ nest obj L'}
    (r : U ≅ p.eval obj hom) :
    tensorHom (𝟙 (obj x)) U ≅ (p.lift x).eval obj hom :=
  tensorIso (Iso.refl _) r ≪≫ (p.evalLift obj hom x).symm

/-- A single layer read with a letter in front. -/
theorem readLift_single (x : O) {f : Layer G L L'} {U : nest obj L ⟶ nest obj L'}
    (r : U ≅ f.eval obj hom) :
    readLift hom (p := Layers.single f) x (r ≪≫ (ρ_ _).symm) =
      tensorIso (Iso.refl _) r ≪≫ (ρ_ _).symm := by
  rw [readLift, evalLift_single, tensorIso_refl_trans, Iso.trans_symm, Iso.trans_assoc,
    ← Iso.trans_assoc (tensorIso _ (ρ_ (f.eval obj hom)).symm), Iso.self_symm_id, Iso.refl_trans]

/-- A single layer read in front of a path. -/
theorem readComp_single {f : Layer G L L'} {q : Layers G L' L''}
    {U : nest obj L ⟶ nest obj L'} {V : nest obj L' ⟶ nest obj L''}
    (r : U ≅ f.eval obj hom) (r' : V ≅ q.eval obj hom) :
    (readComp hom (p := Layers.single f) (r ≪≫ (ρ_ _).symm) r').hom =
      r.hom ▷ V ≫ f.eval obj hom ◁ r'.hom := by
  simp only [readComp, Layers.evalAppend, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Layers.eval]
  bicategory

/-- The cell between the paths on which a cell is read, from members for its two halves. -/
theorem mem_read_trans (h : IsLayerCongruence (obj := obj) (hom := hom) P)
    {p q s : Layers G L L'} {U V W : nest obj L ⟶ nest obj L'} {r : U ≅ p.eval obj hom}
    {r' : V ≅ q.eval obj hom} {r'' : W ≅ s.eval obj hom} {i : U ≅ V} {j : V ≅ W}
    (hi : P (r.symm ≪≫ i ≪≫ r')) (hj : P (r'.symm ≪≫ j ≪≫ r'')) :
    P (r.symm ≪≫ (i ≪≫ j) ≪≫ r'') := by
  convert h.trans hi hj using 1
  ext
  simp

/-- The inverse of a cell read as a member is one. -/
theorem mem_read_symm (h : IsLayerCongruence (obj := obj) (hom := hom) P)
    {p q : Layers G L L'} {U V : nest obj L ⟶ nest obj L'} {r : U ≅ p.eval obj hom}
    {r' : V ≅ q.eval obj hom} {i : U ≅ V} (hi : P (r.symm ≪≫ i ≪≫ r')) :
    P (r'.symm ≪≫ i.symm ≪≫ r) := by
  convert h.symm hi using 1
  ext
  simp

/-- A cell read as a member, in front of a further reading. -/
theorem mem_read_whiskerRight (h : IsLayerCongruence (obj := obj) (hom := hom) P)
    {p q : Layers G L L'} {s : Layers G L' L''} {U V : nest obj L ⟶ nest obj L'}
    {W : nest obj L' ⟶ nest obj L''} {r : U ≅ p.eval obj hom} {r' : V ≅ q.eval obj hom}
    (r'' : W ≅ s.eval obj hom) {i : U ≅ V} (hi : P (r.symm ≪≫ i ≪≫ r')) :
    P ((readComp hom r r'').symm ≪≫ whiskerRightIso i W ≪≫ readComp hom r' r'') := by
  convert h.append s hi using 1
  ext
  simp only [readComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    whiskerLeft_inv_hom_assoc]

/-- A cell read as a member, behind a further reading. -/
theorem mem_read_whiskerLeft (h : IsLayerCongruence (obj := obj) (hom := hom) P)
    {p : Layers G L L'} {q s : Layers G L' L''} {U : nest obj L ⟶ nest obj L'}
    {V W : nest obj L' ⟶ nest obj L''} (r : U ≅ p.eval obj hom) {r' : V ≅ q.eval obj hom}
    {r'' : W ≅ s.eval obj hom} {i : V ≅ W} (hi : P (r'.symm ≪≫ i ≪≫ r'')) :
    P ((readComp hom r r').symm ≪≫ whiskerLeftIso U i ≪≫ readComp hom r r'') := by
  convert h.prependPath p hi using 1
  ext
  simp only [readComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, inv_hom_whiskerRight_assoc]

/-- Three readings put together in either order. -/
theorem mem_read_assoc (h : IsLayerCongruence (obj := obj) (hom := hom) P) {L''' : List O}
    {p : Layers G L L'} {q : Layers G L' L''} {s : Layers G L'' L'''}
    {U : nest obj L ⟶ nest obj L'} {V : nest obj L' ⟶ nest obj L''}
    {W : nest obj L'' ⟶ nest obj L'''} (r : U ≅ p.eval obj hom) (r' : V ≅ q.eval obj hom)
    (r'' : W ≅ s.eval obj hom) :
    P ((readComp hom (readComp hom r r') r'').symm ≪≫ α_ U V W ≪≫
      readComp hom r (readComp hom r' r'')) :=
  mem_of_eqToHom h (Layers.append_assoc _ _ _) _
    (assoc_comparison _ _ _ _ _ _ _ _ (Layers.evalAppend_assoc _ _ _))

/-- A reading followed by the empty one. -/
theorem mem_read_rightUnit (h : IsLayerCongruence (obj := obj) (hom := hom) P)
    {p : Layers G L L'} {U : nest obj L ⟶ nest obj L'} (r : U ≅ p.eval obj hom) :
    P ((readComp hom r (Iso.refl ((Layers.nil (G := G) L').eval obj hom))).symm ≪≫ ρ_ U ≪≫ r) := by
  refine mem_of_eqToHom h (Layers.append_nil _) _ ?_
  rw [← Layers.evalAppend_nil]
  simp [readComp]

/-- A reading of two parts with a letter in front. -/
theorem mem_read_liftComp (h : IsLayerCongruence (obj := obj) (hom := hom) P) (x : O)
    {p : Layers G L L'} {q : Layers G L' L''} {U : nest obj L ⟶ nest obj L'}
    {V : nest obj L' ⟶ nest obj L''} (r : U ≅ p.eval obj hom) (r' : V ≅ q.eval obj hom) :
    P (p := (p.lift x).append (q.lift x)) (q := (p.append q).lift x)
      ((readComp hom (readLift hom x r) (readLift hom x r')).symm ≪≫ compTensorLeft (obj x) U V ≪≫
        readLift hom x (readComp hom r r')) := by
  refine mem_of_eqToHom h (Layers.lift_append x _ _).symm _ ?_
  refine lift_comparison (obj x) _ _ _ _ _ _ _ _ ?_
  rw [← Layers.evalLift_append, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A cell read as a member, with a letter in front. -/
theorem mem_read_lift (h : IsLayerCongruence (obj := obj) (hom := hom) P) (x : O)
    {p q : Layers G L L'} {U V : nest obj L ⟶ nest obj L'} {r : U ≅ p.eval obj hom}
    {r' : V ≅ q.eval obj hom} {i : U ≅ V} (hi : P (r.symm ≪≫ i ≪≫ r')) :
    P ((readLift hom x r).symm ≪≫ tensorIso (Iso.refl _) i ≪≫ readLift hom x r') := by
  convert h.lift x hi using 1
  simp only [readLift, Iso.trans_symm, Iso.symm_symm_eq, tensorIso_refl_trans, Iso.trans_assoc]
  rfl

variable {a b : O} {K : Type t} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {d : K → (unit ⟶ tensorObj (obj a) (obj b))} {rem : ∀ L, G (a :: b :: L) L}
  {ins : K → ∀ L, G L (a :: b :: L)} {ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L)}
  {η : ∀ k L, hom (ins k L) ≅ coevHead (d k) (nest obj L)} {k₀ : K}
  {φ' : SymmetricMonoidalBicategoryData.zigzagFst e (d k₀ ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : SymmetricMonoidalBicategoryData.zigzagSnd e (d k₀ ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- An inserting layer as a reading of its coevaluation. -/
abbrev readIns (η : ∀ k L, hom (ins k L) ≅ coevHead (d k) (nest obj L)) (k : K) (L : List O) :
    coevHead (d k) (nest obj L) ≅ (Layers.single (.of (ins k L))).eval obj hom :=
  (η k L).symm ≪≫ (ρ_ _).symm

/-- An inserting layer read with a letter in front. -/
theorem readLift_readIns (x : O) (k : K) (L : List O) :
    readLift hom (p := Layers.single (.of (ins k L))) x (readIns η k L) =
      tensorIso (Iso.refl (𝟙 (obj x))) (η k L).symm ≪≫ (ρ_ _).symm :=
  readLift_single x (f := Layer.of (ins k L)) (η k L).symm

/-- A letter slides forward past an old insertion, read on paths. -/
theorem HasHeadMoves.mem_coevHeadSlide (h : HasHeadMoves ε η k₀ φ' φ P) (k : K) (x : O)
    (L : List O) :
    P ((readComp hom (readLift hom x (readIns η k L))
        (SwapWord.pathIso hom (.comp (.swap x a (b :: L)) (.lift a (.swap x b L))))).symm ≪≫
      coevHeadSlide (d k) (obj x) (nest obj L) ≪≫ readIns η k (x :: L)) := by
  refine (congrArg (fun i => P (p := (Layers.cons (.cons x (.of (ins k L)))
        (.cons (.swap x a (b :: L)) (.single (.cons a (.swap x b L))))))
      (q := Layers.single (.of (ins k (x :: L)))) i) (Iso.ext ?_)).mpr (h.slideIns k x L)
  rw [readLift_readIns, show tensorIso (Iso.refl (𝟙 (obj x))) (η k L).symm =
    (tensorIso (Iso.refl (𝟙 (obj x))) (η k L)).symm from rfl]
  simp only [↓pathIso_lift_swap, SwapWord.pathIso, insertSlide, readIns, readComp,
    Layers.evalAppend, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  generalize tensorIso (Iso.refl (𝟙 (obj x))) (η k L) = T
  dsimp only [SwapWord.eval, Layer.eval]
  bicategory

/-- A letter slides back past an old insertion, read on paths. -/
theorem HasHeadMoves.mem_coevHeadShift (h : HasHeadMoves ε η k₀ φ' φ P) (k : K) (x : O)
    (L : List O) :
    P ((readComp hom (readIns η k (x :: L)) (SwapWord.pathIso hom (shiftWord a b x L))).symm ≪≫
      (coevHeadShift (d k) (obj x) (nest obj L)).symm ≪≫
        readLift hom (p := Layers.single (.of (ins k L))) x (readIns η k L)) := by
  have hC := h.congruence
  rw [coevHeadShift_symm]
  exact mem_read_trans hC
    (mem_read_whiskerRight hC _ (mem_read_symm hC (h.mem_coevHeadSlide k x L)))
    (mem_read_trans hC (mem_read_assoc hC _ _ _)
      (mem_read_trans hC
        (mem_read_whiskerLeft hC _
          (mem_wordMove hC h.involution h.braid h.slide (slideBackMove a b x L)))
        (mem_read_rightUnit hC _)))

/-- Two letters slide back past an old insertion, read on paths. -/
theorem HasHeadMoves.mem_coevHeadSlideTwice (h : HasHeadMoves ε η k₀ φ' φ P) (k : K) (y x : O)
    (L : List O) :
    P ((readComp hom (readIns η k (y :: x :: L))
        (SwapWord.pathIso hom (slideTwiceBackWord a b y x L))).symm ≪≫
      coevHeadSlideTwice obj (d k) y x L ≪≫
        readLift hom (p := (Layers.single (.of (ins k L))).lift x) y
          (readLift hom (p := Layers.single (.of (ins k L))) x (readIns η k L))) := by
  have hC := h.congruence
  exact mem_read_trans hC
    (mem_read_symm hC (mem_read_assoc hC (readIns η k (y :: x :: L))
      (SwapWord.pathIso hom (shiftWord a b y (x :: L)))
      (SwapWord.pathIso hom (.lift y (shiftWord a b x L)))))
    (mem_read_trans hC (mem_read_whiskerRight hC _ (h.mem_coevHeadShift k y (x :: L)))
      (mem_read_trans hC (mem_read_liftComp hC y _ _)
        (mem_read_lift hC y (h.mem_coevHeadShift k x L))))

/-- An insertion pushed behind another, with the comparisons of the forms of both paths. -/
theorem natIns_ins_step {B : Type u} [Bicategory.{w, v} B] {z p q : B} {cd cc H : z ⟶ p}
    {cd' cc' H' : p ⟶ q} {Gd Gc GH : p ⟶ q} {R Rp : q ⟶ q} (η : H ≅ cc) (η' : H' ≅ cc')
    (T : GH ≅ Gc) (N : cd ≫ cc' ≅ cc ≫ Gd) (N' : cc ≫ cd' ≅ cd ≫ Gc)
    (NH : H ≫ cd' ≅ cd ≫ GH) (hNH : NH.hom ≫ cd ◁ T.hom = η.hom ▷ cd' ≫ N'.hom)
    (Sd : cd' ≫ R ≅ Gd) (Sc : cc' ≫ R ≅ Gc) (J : R ≫ R ≅ 𝟙 q) (π : R ≅ Rp)
    (hN : N = (ρ_ _).symm ≪≫ whiskerLeftIso _ J.symm ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso Sc _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso N'.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ Sd) :
    cd ◁ (ρ_ H').hom ≫ cd ◁ η'.hom ≫ N.hom ≫ η.inv ▷ Gd ≫ H ◁ (Sd.inv ≫ cd' ◁ π.hom) ≫
        (α_ _ _ _).inv ≫ NH.hom ▷ Rp ≫ (α_ _ _ _).hom =
      cd ◁ ((ρ_ H').hom ≫ η'.hom ≫ (ρ_ cc').inv ≫ cc' ◁ J.inv ≫ (α_ _ _ _).inv ≫
        Sc.hom ▷ R ≫ T.inv ▷ R ≫ GH ◁ π.hom) := by
  subst hN
  have hNH' : η.inv ▷ cd' ≫ NH.hom = N'.hom ≫ cd ◁ T.inv := by
    rw [← cancel_epi (η.hom ▷ cd'), hom_inv_whiskerRight_assoc,
      ← cancel_mono (cd ◁ T.hom), hNH]
    simp
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ cd ◁ (η'.hom ≫ (ρ_ cc').inv ≫ cc' ◁ J.inv ≫ (α_ _ _ _).inv ≫ Sc.hom ▷ R) ⊗≫
          N'.inv ▷ R ⊗≫ (cc ◁ Sd.hom ≫ η.inv ▷ Gd) ⊗≫ H ◁ Sd.inv ⊗≫
          H ◁ cd' ◁ π.hom ⊗≫ NH.hom ▷ Rp ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ cd ◁ (η'.hom ≫ (ρ_ cc').inv ≫ cc' ◁ J.inv ≫ (α_ _ _ _).inv ≫ Sc.hom ▷ R) ⊗≫
          N'.inv ▷ R ⊗≫ η.inv ▷ (cd' ≫ R) ⊗≫ H ◁ (Sd.hom ≫ Sd.inv) ⊗≫
          ((H ≫ cd') ◁ π.hom ≫ NH.hom ▷ Rp) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ cd ◁ (η'.hom ≫ (ρ_ cc').inv ≫ cc' ◁ J.inv ≫ (α_ _ _ _).inv ≫ Sc.hom ▷ R) ⊗≫
          (N'.inv ≫ η.inv ▷ cd' ≫ NH.hom) ▷ R ⊗≫ cd ◁ GH ◁ π.hom ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, whisker_exchange]; bicategory
    _ = _ := by rw [hNH', Iso.inv_hom_id_assoc]; bicategory

/-- The comparisons at the ends of the interchange with the new pair. -/
theorem natIns_ins_frame {B : Type u} [Bicategory.{w, v} B] {z p q : B} {cd cc H : z ⟶ p}
    {cd' cc' H' Gd GH : p ⟶ q} {Rp : q ⟶ q} (f : H' ⟶ cc') (n : cd ≫ cc' ⟶ cc ≫ Gd) (i : cc ⟶ H)
    (j : Gd ⟶ cd' ≫ Rp) (n' : H ≫ cd' ⟶ cd ≫ GH) (E : Rp ≫ 𝟙 q ⟶ Rp) (hE : (ρ_ Rp).hom = E) :
    cd ◁ (ρ_ H').hom ≫ cd ◁ f ≫ n ≫ i ▷ Gd ≫ H ◁ j ≫ (α_ _ _ _).inv ≫ n' ▷ Rp ≫ (α_ _ _ _).hom =
      cd ◁ (λ_ (H' ≫ 𝟙 q)).inv ≫ (α_ _ _ _).inv ≫ (ρ_ cd).hom ▷ (H' ≫ 𝟙 q) ≫ cd ◁ (ρ_ H').hom ≫
        cd ◁ f ≫ n ≫ i ▷ Gd ≫ H ◁ (ρ_ Gd).inv ≫
          H ◁ (j ▷ 𝟙 q ≫ (α_ _ _ _).hom ≫ cd' ◁ E) ≫
            (α_ _ _ _).inv ≫ n' ▷ Rp ≫ (α_ _ _ _).hom := by
  subst hE
  bicategory

/-- An old insertion commutes with the new pair at the head. -/
theorem HasHeadMoves.natIns_ins (h : HasHeadMoves ε η k₀ φ' φ P)
    (d' : unit ⟶ tensorObj (obj a) (obj b)) (k : K) (L : List O) :
    Inserted d' P (insertInterchange (ins := stageIns G ins (some k)) (stageIso η d' (some k))
      (Layer.of (InsertLayer.ins L))) := by
  have hC := h.congruence
  obtain ⟨m, hm⟩ := exists_coevHeadNat_coevHead (d k) d' L
  have h₀ := mem_read_rightUnit hC (p := Layers.single (.of (ins k (a :: b :: L))))
    (readIns η k (a :: b :: L))
  have h₁ := mem_read_symm hC h₀
  have h₂ := mem_read_whiskerLeft hC (readIns η k (a :: b :: L))
    (mem_read_symm hC (mem_wordMove hC h.involution h.braid h.slide m))
  have h₃ := mem_read_symm hC (mem_read_assoc hC (readIns η k (a :: b :: L))
    (SwapWord.pathIso hom (slideTwiceBackWord a b a b L))
    (SwapWord.pathIso hom (slideTwiceBackWord a b a b L)))
  have h₄ := mem_read_whiskerRight hC (SwapWord.pathIso hom (slideTwiceBackWord a b a b L))
    (h.mem_coevHeadSlideTwice k a b L)
  have hmem := mem_read_trans hC h₁ (mem_read_trans hC h₂ (mem_read_trans hC h₃ h₄))
  refine (Agrees.once hmem).of_eq ?_
  have hNH : (coevHeadNat d' (hom (ins k L))).hom ≫ coevHead d' (nest obj L) ◁
      (tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) (η k L))).hom =
      (η k L).hom ▷ coevHead d' (nest obj (a :: b :: L)) ≫
        (coevHeadNat d' (coevHead (d k) (nest obj L))).hom := by
    have n := coevHeadNat_natural d' (η k L).hom
    simp only [BicatSquare.IsNatural] at n
    exact n.symm
  have key := natIns_ins_step (η k L) (η k (a :: b :: L))
    (tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) (η k L))) _ _ _ hNH
    (coevHeadSlideTwice obj d' a b L) (coevHeadSlideTwice obj (d k) a b L) (m.eval obj)
    ((slideTwiceBackWord a b a b L).pathIso hom (G := G)) hm
  have hLL : readLift hom (p := (Layers.single (.of (ins k L))).lift b) a
      (readLift hom (p := Layers.single (.of (ins k L))) b (readIns η k L)) =
      tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) (η k L).symm) ≪≫
        (ρ_ _).symm :=
    (congrArg (readLift hom a) (readLift_readIns b k L)).trans
      (readLift_single a (f := Layer.cons b (.of (ins k L))) _)
  rw [hLL]
  simp only [whiskerLeftIso_hom, readIns, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv]
  refine Eq.trans ?_ (key.symm.trans ?_)
  · congr 1
    simp only [Category.assoc, whiskerRightIso_hom]
    congr 6
    exact readComp_single (f := Layer.cons a (Layer.cons b (.of (ins k L))))
      (tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) (η k L))).symm
      ((slideTwiceBackWord a b a b L).pathIso hom (G := G))
  · simp only [extractIso, Extracted.consIso, insertNat, BicatSquare.changeEnds,
      Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv,
      id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
      Category.assoc, insertSplitIso_cons_cons_ins,
      show ∀ (L : List O), insertSplitIso (G := G) hom d' (a := a) (b := b)
        (.of (InsertLayer.ins L)) = (ρ_ _).symm from fun _ => rfl,
      show ∀ (L : List O), insertSplitIso (G := G) hom d' (a := a) (b := b)
        (.of (stageIns G ins (some k) L)) = Iso.refl _ from fun _ => rfl]
    have hev : (ρ_ ((slideTwiceBackWord a b a b L).path.eval obj hom)).hom =
        ((slideTwiceBackWord a b a b L).path.evalAppend obj hom
          (Layers.nil (G := G) _)).inv := by
      rw [← cancel_epi ((slideTwiceBackWord a b a b L).path.evalAppend obj hom (.nil _)).hom,
        Iso.hom_inv_id]
      exact (Layers.evalAppend_nil _).trans (eqToHom_refl _ _)
    exact natIns_ins_frame (η k (a :: b :: L)).hom
      (coevHeadNat (d k) (coevHead d' (nest obj L))).hom (η k L).inv
      ((coevHeadSlideTwice obj d' a b L).inv ≫ coevHead d' (nest obj (a :: b :: L)) ◁
        ((slideTwiceBackWord a b a b L).pathIso hom (G := G)).hom)
      (coevHeadNat d' (hom (ins k L))).hom _ hev

end CobordismLow
