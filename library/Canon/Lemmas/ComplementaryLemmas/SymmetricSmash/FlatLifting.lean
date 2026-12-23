import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Functor
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Lifting

/-!
# Flat symmetric spectra lift along equivariant trivial fibrations

A morphism from a flat symmetric spectrum lifts along every morphism whose levels are equivariant
trivial fibrations. The lift is made level by level. On the simplices of a level that come from
lower levels it is forced; since the spectrum is flat, they form the smash product with the sphere
spectrum without its bottom level, so the forced values are well defined.

## Main results

* `ComplementaryLemmas.SymmetricSmash.exists_lift_of_isFlat`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum FoundationalLemmas

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

namespace FlatLifting

variable {A X Y Z Q : SSet.SymmetricSpectrum.{u}}

/-! ### The sphere spectrum without its bottom level -/

/-- The levels of the sphere spectrum, the bottom one replaced by the base point. -/
def positiveLevel (q : ℕ) : (sphereSpectrum.{u}.X q).Subcomplex where
  obj k := {s | q = 0 → s = pt sphereSpectrum.{u} q k}
  map θ _ hs h := (congrArg _ (hs h)).trans (map_pt θ)

/-- The sphere spectrum without its bottom level. -/
def positiveSphere : SSet.SymmetricSpectrum.{u} :=
  Elements.spectrum
    { X q := positiveLevel q
      pt q k := ⟨pt sphereSpectrum.{u} q k, fun _ => rfl⟩
      ac γ s := ⟨mv γ s.1, fun h => (congrArg _ (s.2 h)).trans (mv_pt γ)⟩
      st s t := ⟨st (X := sphereSpectrum.{u}) s.1 t, fun h => absurd h (Nat.succ_ne_zero _)⟩
      map_pt _ _ _ θ := Subtype.ext (map_pt θ)
      map_ac _ _ _ θ γ s := Subtype.ext (map_mv γ θ s.1)
      map_st _ _ _ θ s t := Subtype.ext (map_st θ s.1 t)
      ac_one _ _ s := Subtype.ext (mv_refl s.1)
      ac_mul _ _ γ δ s := Subtype.ext (mv_mv δ γ s.1).symm
      ac_pt _ _ γ := Subtype.ext (mv_pt γ)
      st_pt _ _ t := Subtype.ext (st_pt t)
      st_boundary _ _ s _ ht := Subtype.ext (st_boundary s.1 ht)
      st_ac _ _ γ s t := Subtype.ext (st_mv γ s.1 t)
      st_st _ _ s t t' := Subtype.ext (st_st s.1 t t') }

/-- The inclusion into the sphere spectrum. -/
def positiveι : positiveSphere.{u} ⟶ sphereSpectrum.{u} :=
  homOf (fun _ _ s => s.1) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)

instance mono_positiveι (q : ℕ) : Mono (Hom.app positiveι.{u} q) := by
  have (k : SimplexCategoryᵒᵖ) : Mono ((Hom.app positiveι.{u} q).app k) :=
    (mono_iff_injective _).2 fun _ _ h => Subtype.ext h
  exact NatTrans.mono_of_mono_app _

/-! ### Cutting off the structure maps -/

section

variable (X) (n : ℕ)

/-- The structure maps into the levels below `n`, and trivial ones into the others. -/
def cutσ (m : ℕ) : X.X m ⊗ Δ[1] ⟶ X.X (m + 1) :=
  if m + 1 < n then X.σ m else toUnit _ ≫ X.base (m + 1)

variable {n} {m : ℕ} {k : SimplexCategoryᵒᵖ}

theorem cutσ_of_lt (h : m + 1 < n) (x : (X.X m).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    (cutσ X n m).app k ⟨x, t⟩ = st x t := by
  rw [cutσ, if_pos h]
  rfl

theorem cutσ_of_le (h : n ≤ m + 1) (x : (X.X m).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    (cutσ X n m).app k ⟨x, t⟩ = pt X (m + 1) k := by
  rw [cutσ, if_neg h.not_gt]
  rfl

variable (n)

/-- The levels of `X`, with trivial structure maps into the levels from `n` on. -/
def cut : SSet.SymmetricSpectrum.{u} :=
  ofSwap X.X X.base X.act X.act_base (cutσ X n)
    (fun m => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
      rcases lt_or_ge (m + 1) n with h | h
      · exact (cutσ_of_lt X h (pt X m k) x.2).trans (st_pt x.2)
      · exact cutσ_of_le X h (pt X m k) x.2))
    (fun m => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
      rcases lt_or_ge (m + 1) n with h | h
      · exact (cutσ_of_lt X h x.1 _).trans (st_boundary x.1 x.2.2)
      · exact cutσ_of_le X h x.1 _))
    (fun m γ k x t => by
      rcases lt_or_ge (m + 1) n with h | h
      · rw [cutσ_of_lt X h, cutσ_of_lt X h]
        exact st_mv γ x t
      · rw [cutσ_of_le X h, cutσ_of_le X h]
        exact (mv_pt (up γ)).symm)
    (fun m k x s t => by
      rcases lt_or_ge (m + 1 + 1) n with h | h
      · have h' : m + 1 < n := by omega
        rw [cutσ_of_lt X h, cutσ_of_lt X h, cutσ_of_lt X h', cutσ_of_lt X h']
        exact st_st x s t
      · rw [cutσ_of_le X h, cutσ_of_le X h]
        exact (mv_pt (swp m)).symm)

end

/-! ### The action of the sphere spectrum -/

/-- Morphisms commute with the action of the sphere spectrum. -/
theorem hom_sphereAction (f : X ⟶ Y) {p q : ℕ} {k : SimplexCategoryᵒᵖ} (x : (X.X p).obj k)
    (s : (sphereSpectrum.{u}.X q).obj k) :
    (Hom.app f (p + q)).app k ((SymmetricRing.sphereAction X p q).app k ⟨x, s⟩) =
      (SymmetricRing.sphereAction Y p q).app k ⟨(Hom.app f p).app k x, s⟩ := by
  have h : (SymmetricRing.ofHom (𝟙 X)).comp f = precompLeft (SymmetricRing.ofHom (𝟙 Y)) f :=
    SymmetricRing.bimorphismSphereEquiv.injective <| (toHom_comp _ f).trans <|
      (congrArg (· ≫ f) (toHom_ofHom (𝟙 X))).trans <| (Category.id_comp f).trans <|
        (Category.comp_id f).symm.trans <| (congrArg (f ≫ ·) (toHom_ofHom (𝟙 Y))).symm.trans
          (toHom_precompLeft _ f).symm
  exact congrArg (fun b : Bimorphism X sphereSpectrum.{u} Y => (b.b p q (p + q) rfl).app k ⟨x, s⟩) h

/-- The positive simplices of the sphere spectrum act trivially on the levels from `n` on. -/
theorem sphereAction_cut (n : ℕ) {p q : ℕ} {k : SimplexCategoryᵒᵖ} (hp : n ≤ p)
    (x : (X.X p).obj k) (s : (positiveSphere.{u}.X q).obj k) :
    (SymmetricRing.sphereAction (cut X (n + 1)) p q).app k ⟨x, (Hom.app positiveι.{u} q).app k s⟩ =
      pt X (p + q) k := by
  obtain ⟨s, hs⟩ := s
  cases q with
  | zero =>
    obtain rfl := hs rfl
    rfl
  | succ q =>
    match s with
    | none => rfl
    | some v => exact cutσ_of_le X (by omega) _ _

variable (X) in
/-- The action of the positive simplices of the sphere spectrum depends only on the levels
below `n`. -/
theorem cut_app_eq (n : ℕ) {p q r : ℕ} (h : p + q = r) {k : SimplexCategoryᵒᵖ} {x y : (X.X p).obj k}
    (hxy : p < n → x = y) (s : (positiveSphere.{u}.X q).obj k) :
    (((SymmetricRing.ofHom (𝟙 (cut X (n + 1)))).precompRight positiveι.{u}).b p q r h).app k
        ⟨x, s⟩ =
      (((SymmetricRing.ofHom (𝟙 (cut X (n + 1)))).precompRight positiveι.{u}).b p q r h).app k
        ⟨y, s⟩ := by
  subst h
  rcases lt_or_ge p n with hp | hp
  · rw [hxy hp]
  · exact (sphereAction_cut n hp x s).trans (sphereAction_cut n hp y s).symm

/-- The action of the positive simplices of the sphere spectrum: they raise the level, so it is
defined one level further. -/
def cutAction (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) :
    Bimorphism (cut X n) positiveSphere.{u} (cut X (n + 1)) :=
  let μ := (SymmetricRing.ofHom (𝟙 (cut X (n + 1)))).precompRight positiveι.{u}
  { b := μ.b
    base_left := μ.base_left
    base_right := μ.base_right
    equivariant := μ.equivariant
    σ_right := μ.σ_right
    σ_left p q := by
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, s⟩, t⟩ => ?_)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (μ.σ_left p q) k) ⟨⟨x, s⟩, t⟩).trans
        (congrArg (((cut X (n + 1)).act (p + q + 1) _).hom.app k) ?_)
      exact cut_app_eq X n _ (fun hp =>
        (cutσ_of_lt X (Nat.lt_succ_of_lt hp) x t).trans (cutσ_of_lt X hp x t).symm) s }

/-! ### The lower levels -/

/-- The map to the cut off spectrum: the identity below level `n`, and trivial from there on. -/
def toCut (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) : X ⟶ cut X n :=
  homOf (fun m k x => if m < n then x else pt X m k)
    (fun m k k' θ x => by
      by_cases h : m < n
      · exact (congrArg _ (if_pos h)).trans (if_pos h).symm
      · exact (congrArg _ (if_neg h)).trans ((map_pt θ).trans (if_neg h).symm))
    (fun m k => ite_self _)
    (fun m k γ x => by
      by_cases h : m < n
      · exact (if_pos h).trans (congrArg _ (if_pos h)).symm
      · exact (if_neg h).trans ((mv_pt γ).symm.trans (congrArg _ (if_neg h)).symm))
    (fun m k x t => by
      rcases lt_or_ge (m + 1) n with h | h
      · exact (if_pos h).trans <| (congrArg (st (X := X) · t) (if_pos (by omega))).symm.trans
          (cutσ_of_lt X h _ t).symm
      · exact (if_neg h.not_gt).trans (cutσ_of_le X h _ t).symm)

/-- A morphism, between the cut off spectra. -/
def cutHom (f : X ⟶ Y) (n : ℕ) : cut X n ⟶ cut Y n where
  app m := Hom.app f m
  base m := Hom.base f m
  act m := Hom.act f m
  σ m := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
    rcases lt_or_ge (m + 1) n with h | h
    · exact (congrArg _ (cutσ_of_lt X h x t)).trans <|
        (hom_st f x t).trans (cutσ_of_lt Y h _ t).symm
    · exact (congrArg _ (cutσ_of_le X h x t)).trans <|
        (hom_pt f (m + 1) k).trans (cutσ_of_le Y h _ t).symm)

variable (A) in
/-- The simplices of a symmetric spectrum that come from lower levels. -/
def latch : smash A positiveSphere.{u} ⟶ A :=
  smashWhiskerLeft A positiveι ≫ (rightUnitIso A).hom

theorem latch_pair {p q : ℕ} {k : SimplexCategoryᵒᵖ} (a : (A.X p).obj k)
    (s : (positiveSphere.{u}.X q).obj k) :
    (Hom.app (latch A) (p + q)).app k (pair A positiveSphere a s) =
      (SymmetricRing.sphereAction A p q).app k ⟨a, (Hom.app positiveι q).app k s⟩ := by
  rw [latch, comp_app_apply, smashWhiskerLeft_pair]
  exact homEquiv_symm_pair _ _ _

theorem mono_latch (hA : IsFlat A) (n : ℕ) : Mono (Hom.app (latch A) n) := by
  have := hA positiveι.{u} (fun q => inferInstance) n
  exact mono_comp (Hom.app (smashWhiskerLeft A positiveι) n) (Hom.app (rightUnitIso A).hom n)

/-- A morphism that is defined below level `n`, on the simplices of level `n` that come from lower
levels. -/
def extend {n : ℕ} (g : A ⟶ cut Z n) : smash A positiveSphere.{u} ⟶ cut Z (n + 1) :=
  (homEquiv A positiveSphere (cut Z (n + 1))).symm (precompLeft (cutAction Z n) g)

theorem extend_pair {n : ℕ} (g : A ⟶ cut Z n) {p q : ℕ} {k : SimplexCategoryᵒᵖ} (a : (A.X p).obj k)
    (s : (positiveSphere.{u}.X q).obj k) :
    (Hom.app (extend g) (p + q)).app k (pair A positiveSphere a s) =
      (SymmetricRing.sphereAction (cut Z (n + 1)) p q).app k
        ⟨(Hom.app g p).app k a, (Hom.app positiveι q).app k s⟩ :=
  homEquiv_symm_pair _ _ _

theorem extend_comp (p : Z ⟶ Q) (f : A ⟶ Q) {n : ℕ} (g : A ⟶ cut Z n)
    (hg : ∀ m < n, Hom.app g m ≫ Hom.app p m = Hom.app f m) :
    Hom.app (extend g) n ≫ Hom.app p n = Hom.app (latch A) n ≫ Hom.app f n := by
  have h : extend g ≫ cutHom p (n + 1) = latch A ≫ f ≫ toCut Q (n + 1) :=
    smash_hom_ext fun m q k a s => by
      refine ((congrArg ((Hom.app (cutHom p (n + 1)) (m + q)).app k) (extend_pair g a s)).trans
        (hom_sphereAction (cutHom p (n + 1)) _ _)).trans (Eq.trans ?_
          ((congrArg ((Hom.app (f ≫ toCut Q (n + 1)) (m + q)).app k) (latch_pair a s)).trans
            (hom_sphereAction (f ≫ toCut Q (n + 1)) a _)).symm)
      exact cut_app_eq Q n (p := m) (x := (Hom.app p m).app k ((Hom.app g m).app k a))
        (y := (Hom.app (f ≫ toCut Q (n + 1)) m).app k a) rfl
        (fun hm => (app_eq (hg m hm) k a).trans (if_pos (by omega)).symm) s
  refine (congrArg (fun φ => Hom.app φ n) h).trans (congrArg (Hom.app (latch A) n ≫ ·) ?_)
  exact NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => if_pos (by omega))

/-- The simplices of level one of the sphere spectrum. -/
def circle {k : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj k) : (positiveSphere.{u}.X 1).obj k :=
  ⟨st (X := sphereSpectrum.{u}) (n := 0) (some ⟨Fin.elim0, fun i => i.elim0⟩) t,
    fun h => absurd h one_ne_zero⟩

/-- The circle acts by the structure map. -/
theorem sphereAction_circle {p : ℕ} {k : SimplexCategoryᵒᵖ} (x : (X.X p).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) :
    (SymmetricRing.sphereAction X p 1).app k ⟨x, (Hom.app positiveι 1).app k (circle t)⟩ =
      st x t :=
  app_eq ((SymmetricRing.ofHom (𝟙 X)).σ_right p 0) k
    ⟨x, some ⟨Fin.elim0, fun i => i.elim0⟩, t⟩

/-- A lift that is defined below level `n` extends to level `n`. -/
theorem exists_extension (hA : IsFlat A) {p : Z ⟶ Q} (hp : equivariantTrivialFibrations p)
    (f : A ⟶ Q) {n : ℕ} (g : A ⟶ cut Z n)
    (hg : ∀ m < n, Hom.app g m ≫ Hom.app p m = Hom.app f m) :
    ∃ g' : A ⟶ cut Z (n + 1), (∀ m < n + 1, Hom.app g' m ≫ Hom.app p m = Hom.app f m) ∧
      ∀ m < n, Hom.app g' m = Hom.app g m := by
  have := mono_latch hA n
  obtain ⟨e, he, hl, hq⟩ := hp n ((smash A positiveSphere).act n) (A.act n) (Hom.app (latch A) n)
    (Hom.app (extend g) n) (Hom.app f n) (Hom.act (latch A) n) (Hom.act (extend g) n) (Hom.act f n)
    (extend_comp p f g hg)
  let G : ∀ m, A.X m ⟶ Z.X m := Function.update (fun m => Hom.app g m) n e
  have hn : G n = e := Function.update_self ..
  have hG (m : ℕ) (hm : m ≠ n) : G m = Hom.app g m := Function.update_of_ne hm ..
  refine ⟨{ app := G, base := fun m => ?_, act := fun m γ => ?_, σ := fun m => ?_ },
    fun m hm => ?_, fun m hm => hG m hm.ne⟩
  · rcases eq_or_ne m n with rfl | hm
    · exact (congrArg (A.base m ≫ ·) hn).trans <|
        (congrArg (· ≫ e) (Hom.base (latch A) m)).symm.trans <|
          (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl).trans (Hom.base (extend g) m))
    · rw [hG m hm]
      exact Hom.base g m
  · rcases eq_or_ne m n with rfl | hm
    · rw [hn]
      exact he γ
    · rw [hG m hm]
      exact Hom.act g m γ
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨a, t⟩ => ?_)
    have hGt (h : m ≠ n) : st (X := Z) ((Hom.app g m).app k a) t = st ((G m).app k a) t :=
      congrArg (st (X := Z) · t) (app_eq (hG m h) k a).symm
    rcases lt_trichotomy (m + 1) n with h | rfl | h
    · exact (app_eq (hG (m + 1) h.ne) k (st a t)).trans <| (hom_st g a t).trans <|
        (cutσ_of_lt Z h ((Hom.app g m).app k a) t).trans <| (hGt (by omega)).trans
          (cutσ_of_lt Z (Nat.lt_succ_of_lt h) _ t).symm
    · exact (app_eq hn k (st a t)).trans <| (congrArg (e.app k)
        ((latch_pair a (circle t)).trans (sphereAction_circle a t))).symm.trans <|
          (app_eq hl k _).trans <| (extend_pair g a (circle t)).trans <|
            (sphereAction_circle (X := cut Z (m + 1 + 1)) ((Hom.app g m).app k a) t).trans <|
              (cutσ_of_lt Z (Nat.lt_succ_self _) ((Hom.app g m).app k a) t).trans <|
                (hGt m.succ_ne_self.symm).trans (cutσ_of_lt Z (Nat.lt_succ_self _) _ t).symm
    · exact (app_eq (hG (m + 1) h.ne') k (st a t)).trans <| (hom_st g a t).trans <|
        (cutσ_of_le Z h.le ((Hom.app g m).app k a) t).trans (cutσ_of_le Z h _ t).symm
  · rcases eq_or_ne m n with rfl | hm'
    · exact (congrArg (· ≫ Hom.app p m) hn).trans hq
    · exact (congrArg (· ≫ Hom.app p m) (hG m hm')).trans (hg m (by omega))

end FlatLifting

open FlatLifting in
/-- **Flat symmetric spectra lift** along the morphisms whose levels are equivariant trivial
fibrations. -/
theorem exists_lift_of_isFlat {A Z Q : SSet.SymmetricSpectrum.{u}} (hA : IsFlat A) (p : Z ⟶ Q)
    (hp : equivariantTrivialFibrations p) (f : A ⟶ Q) : ∃ g : A ⟶ Z, g ≫ p = f := by
  choose next hnext hlow using fun (n : ℕ) (g : {g : A ⟶ cut Z n //
      ∀ m < n, Hom.app g m ≫ Hom.app p m = Hom.app f m}) => exists_extension hA hp f g.1 g.2
  let G (n : ℕ) : {g : A ⟶ cut Z n // ∀ m < n, Hom.app g m ≫ Hom.app p m = Hom.app f m} :=
    Nat.rec ⟨toTrivial A ≫ fromTrivial _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      (fun n g => ⟨next n g, hnext n g⟩) n
  have hG (m : ℕ) : Hom.app (G (m + 2)).1 m = Hom.app (G (m + 1)).1 m :=
    hlow (m + 1) (G (m + 1)) m (Nat.lt_succ_self m)
  refine ⟨
    { app := fun m => Hom.app (G (m + 1)).1 m
      base := fun m => Hom.base (G (m + 1)).1 m
      act := fun m γ => Hom.act (G (m + 1)).1 m γ
      σ := fun m => ?_ },
    Hom.ext (funext fun m => (G (m + 1)).2 m (Nat.lt_succ_self m))⟩
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨a, t⟩ => ?_)
  exact (hom_st (G (m + 2)).1 a t).trans <| (cutσ_of_lt Z (by omega) _ t).trans
    (congrArg (st (X := Z) · t) (app_eq (hG m) k a))

end ComplementaryLemmas.SymmetricSmash
