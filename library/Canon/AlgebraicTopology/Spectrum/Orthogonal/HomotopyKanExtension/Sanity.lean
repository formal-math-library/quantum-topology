import Canon.AlgebraicTopology.Spectrum.Orthogonal.HomotopyKanExtension
import Canon.Lemmas.ComplementaryLemmas.HolimPoints
import Canon.Lemmas.ComplementaryLemmas.TwoObjectCategory
import Canon.Lemmas.FurtherTheory.StolzTeichner.RingMaps

/-!
# Tests for homotopy Kan extensions of diagrams of ring spectra

* `exists_extension`: the Kan extension along a fully faithful functor extends the given functor, up
  to homotopy.
* `nonempty_iso_functionRing`: the Kan extension from a category with one map consists of ring
  spectra of functions.
* `nonempty_homeomorph_holim`: for an ordinary category the cobar construction with the constant
  weight is the homotopy limit of spaces, at every level.
* `nonempty_homeomorph_suspensionMap`: if a topological category has two objects and a space `L` of
  maps between them, the homotopy limit of a constant functor consists of the maps from the
  suspension of `L`.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory Opposite Topology FurtherTheory FurtherNotions

/-- The ring spectra form a topological category: composition is continuous on compact sets. -/
theorem kcontinuous_comp (A B D : OrthogonalRing) :
    KContinuous.{0} fun p : (A ⟶ B) × (B ⟶ D) => p.1 ≫ p.2 := by
  intro K p
  refine continuous_induced_rng.2 (continuous_pi fun n => ?_)
  refine MapSpace.continuous_iff.2 fun {K'} q => ?_
  have h₁ := MapSpace.continuous_iff.1 ((continuous_apply n).comp (continuous_induced_dom.comp
    (continuous_fst.comp p.continuous))) q
  have h₂ := MapSpace.continuous_iff.1 ((continuous_apply n).comp (continuous_induced_dom.comp
    (continuous_snd.comp p.continuous))) (K := .of (K × K')) ⟨_, h₁⟩
  exact h₂.comp (continuous_fst.prodMk continuous_id)

variable {C : Type} [Category.{0} C]

/-! ### Chains -/

namespace ChainSpace

variable {G : C ⥤ TopCat.{0}} {k n : ℕ} {E : Fin (n + 1) → C} (c : ChainSpace G E)

theorem arrow_self (i : Fin (n + 1)) : c.arrow (le_refl i) = 𝟙 (E i) :=
  (ComposableArrows.mkOfObjOfMapSucc E c.2).map_id i

theorem arrow_comp_arrow {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) :
    c.arrow h ≫ c.arrow h' = c.arrow (h.trans h') :=
  ((ComposableArrows.mkOfObjOfMapSucc E c.2).map_comp (homOfLE h) (homOfLE h')).symm

theorem arrow_succ (i : Fin n) : c.arrow i.castSucc_lt_succ.le = c.2 i :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ E c.2 i i.2

/-- The composites are the only maps `Eᵢ ⟶ Eⱼ` that extend the chain to a functor. -/
theorem eq_arrow (f : ∀ i j : Fin (n + 1), i ≤ j → (E i ⟶ E j)) (h₁ : ∀ i, f i i le_rfl = 𝟙 _)
    (h₂ : ∀ i j l h h', f i j h ≫ f j l h' = f i l (h.trans h'))
    (h₃ : ∀ i : Fin n, f _ _ i.castSucc_lt_succ.le = c.2 i) {i j : Fin (n + 1)} (h : i ≤ j) :
    f i j h = c.arrow h := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := Fin.le_zero_iff.1 h
    rw [h₁, arrow_self]
  | succ j hj =>
    rcases h.lt_or_eq with h' | rfl
    · have h'' : i ≤ j.castSucc := Fin.le_castSucc_iff.2 h'
      rw [← h₂ i j.castSucc j.succ h'' j.castSucc_lt_succ.le, h₃, hj h'', ← arrow_succ,
        arrow_comp_arrow]
    · rw [h₁, arrow_self]

theorem comp_arrow (α : Fin (k + 1) →o Fin (n + 1)) {i j : Fin (k + 1)} (h : i ≤ j) :
    (c.comp α).arrow h = c.arrow (α.monotone h) :=
  (eq_arrow (c.comp α) (fun _ _ h => c.arrow (α.monotone h)) (fun _ => c.arrow_self _)
    (fun _ _ _ _ _ => c.arrow_comp_arrow _ _) (fun _ => rfl) h).symm

/-- In a topological category the composites depend continuously on the chain. -/
theorem continuous_arrow [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) {i j : Fin (n + 1)}
    (h : i ≤ j) : Continuous fun c : ChainSpace G E => c.arrow h := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := Fin.le_zero_iff.1 h
    exact continuous_const.congr fun c => (c.arrow_self 0).symm
  | succ j hj =>
    rcases h.lt_or_eq with h' | rfl
    · have h'' : i ≤ j.castSucc := Fin.le_castSucc_iff.2 h'
      refine ((hC _ _ _).comp ((hj h'').prodMk
        ((continuous_apply j).comp continuous_snd))).congr fun c => ?_
      exact (congrArg (c.arrow h'' ≫ ·) (c.arrow_succ j).symm).trans (c.arrow_comp_arrow h'' _)
    · exact continuous_const.congr fun c => (c.arrow_self _).symm

end ChainSpace

/-- The constant weight with value a point. -/
abbrev pointWeight (C : Type) [Category.{0} C] : C ⥤ TopCat.{0} :=
  (Functor.const C).obj (TopCat.of PUnit)

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

/-- Equal chains have equal values. -/
theorem CoherentFamily.map_apply_congr {G : C ⥤ TopCat.{0}} {F : C ⥤ OrthogonalRing} {m n : ℕ}
    (θ : CoherentFamily G F m) {E E' : Fin (n + 1) → C} (h : E = E') {c : ChainSpace G E}
    {c' : ChainSpace G E'} (h₁ : G.map (eqToHom (congrFun h 0)) c.1 = c'.1)
    (h₂ : ∀ i : Fin n, c.2 i ≫ eqToHom (congrFun h i.succ) =
      eqToHom (congrFun h i.castSucc) ≫ c'.2 i) (t : stdSimplex ℝ (Fin (n + 1))) {Y : C}
    {f : E (Fin.last n) ⟶ Y} {f' : E' (Fin.last n) ⟶ Y}
    (hf : eqToHom (congrFun h (Fin.last n)) ≫ f' = f) :
    (F.map f).f m (θ.1 n E (c, t)) = (F.map f').f m (θ.1 n E' (c', t)) := by
  subst h
  obtain rfl : c = c' := Prod.ext (by simpa using h₁) (funext fun i => by simpa using h₂ i)
  obtain rfl : f' = f := by simpa using hf
  rfl

namespace HomotopyKan

/-! ### The homotopy limit is a limit -/

/-- Compatible maps of ring spectra to the mapping spectra of the simplices come from one map to the
cobar construction. -/
theorem existsUnique_lift {G : C ⥤ TopCat.{0}} {F : C ⥤ OrthogonalRing} {B : OrthogonalRing}
    (φ : ∀ n (E : Fin (n + 1) → C), B ⟶ chainRing G F n E)
    (hφ : ∀ m b k n (α : Fin (k + 1) →o Fin (n + 1)) E (c : ChainSpace G E) t,
      (show MapSpace _ _ from (φ n E).f m b) (c, stdSimplex.map α t) =
        (F.map (c.arrow (Fin.le_last (α (Fin.last k))))).f m
          ((show MapSpace _ _ from (φ k (E ∘ α)).f m b) (c.comp α, t))) :
    ∃! ψ : B ⟶ (cobar F).obj (op G), ∀ m b n E,
      (show CoherentFamily G F m from ψ.f m b).1 n E = (φ n E).f m b := by
  refine ⟨{
    f m b := ⟨fun n E => (φ n E).f m b, hφ m b⟩
    continuous_f m := .subtype_mk (continuous_pi fun n => continuous_pi fun E =>
      (φ n E).continuous_f m) _
    f_base m := Subtype.ext (funext₂ fun n E => (φ n E).f_base m)
    f_act m g b := Subtype.ext (funext₂ fun n E => (φ n E).f_act m g b)
    f_σ m l k h b v := Subtype.ext (funext₂ fun n E => (φ n E).f_σ m l k h b v)
    f_μ m l k h b b' := Subtype.ext (funext₂ fun n E => (φ n E).f_μ m l k h b b')
    f_ι := Subtype.ext (funext₂ fun n E => (φ n E).f_ι) }, fun _ _ _ _ => rfl, fun ψ hψ => ?_⟩
  exact orthogonalRing_hom_ext fun m b => Subtype.ext (funext₂ fun n E => hψ m b n E)

/-! ### The extension along a fully faithful functor -/

section Extension

variable (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
  (F : C ⥤ OrthogonalRing) (X : C) {k m n : ℕ} {E : Fin (n + 1) → C}

/-- The objects `X, E₀, …, Eₙ`. -/
def consObj (E : Fin (n + 1) → C) : Fin (n + 2) → C
  | ⟨0, _⟩ => X
  | ⟨i + 1, h⟩ => E ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- A chain with a map `X ⟶ E₀`, as a chain from `X` with the identity of `X`. -/
def extend (c : ChainSpace ((homWeight hC (𝟭 C)).obj (op X)) E) :
    ChainSpace ((homWeight hC (𝟭 C)).obj (op X)) (consObj X E) :=
  (𝟙 X, fun i => match i with
    | ⟨0, _⟩ => c.1
    | ⟨i + 1, h⟩ => c.2 ⟨i, Nat.lt_of_succ_lt_succ h⟩)

/-- The extension of a monotone map by `0 ↦ 0`. -/
def consHom (α : Fin (k + 1) →o Fin (n + 1)) : Fin (k + 2) →o Fin (n + 2) where
  toFun
  | ⟨0, _⟩ => 0
  | ⟨i + 1, h⟩ => (α ⟨i, Nat.lt_of_succ_lt_succ h⟩).succ
  monotone' := by
    rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ h
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd h (by simp)
    · exact Fin.succ_le_succ_iff.2
        (α.monotone (Fin.mk_le_mk.2 (Nat.le_of_succ_le_succ (Fin.mk_le_mk.1 h))))

/-- The point `(1 - u, u t₀, …, u tₙ)` of a simplex. -/
def join (u : unitInterval) (t : stdSimplex ℝ (Fin (n + 1))) : stdSimplex ℝ (Fin (n + 2)) :=
  ⟨(1 - (u : ℝ)) • Pi.single 0 1 + (u : ℝ) • ⇑(stdSimplex.map Fin.succ t),
    convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ 0) (stdSimplex.map Fin.succ t).2
      (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)⟩

theorem join_coe (u : unitInterval) (t : stdSimplex ℝ (Fin (n + 1))) :
    ⇑(join u t) = (1 - (u : ℝ)) • Pi.single 0 1 +
      (u : ℝ) • FunOnFinite.linearMap ℝ ℝ Fin.succ ⇑t := rfl

theorem map_join (α : Fin (k + 1) →o Fin (n + 1)) (u : unitInterval)
    (t : stdSimplex ℝ (Fin (k + 1))) :
    stdSimplex.map (consHom α) (join u t) = join u (stdSimplex.map α t) := by
  refine DFunLike.coe_injective ?_
  have h : consHom α ∘ Fin.succ = Fin.succ ∘ α := rfl
  have h₀ : consHom α 0 = 0 := rfl
  rw [stdSimplex.map_coe, join_coe, join_coe, stdSimplex.map_coe, map_add, map_smul, map_smul,
    FunOnFinite.linearMap_piSingle, h₀]
  have h' := congrArg (fun f => f ⇑t) (congrArg (FunOnFinite.linearMap ℝ ℝ) h)
  simp only [FunOnFinite.linearMap_comp] at h'
  exact congrArg (fun x => (1 - (u : ℝ)) • (Pi.single 0 1 : Fin (n + 2) → ℝ) + (u : ℝ) • x) h'

theorem join_one (t : stdSimplex ℝ (Fin (n + 1))) : join 1 t = stdSimplex.map Fin.succ t :=
  DFunLike.coe_injective (by rw [join_coe]; simp)

theorem join_zero (t : stdSimplex ℝ (Fin (n + 1))) : join 0 t = stdSimplex.vertex 0 :=
  DFunLike.coe_injective (by rw [join_coe]; simp)

theorem continuous_join :
    Continuous fun p : unitInterval × stdSimplex ℝ (Fin (n + 1)) => join p.1 p.2 :=
  .subtype_mk (.add (.smul (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
    continuous_const) (.smul (continuous_subtype_val.comp continuous_fst)
      ((continuous_subtype_val.comp (stdSimplex.continuous_map Fin.succ)).comp continuous_snd))) _

variable {F X} (c : ChainSpace ((homWeight hC (𝟭 C)).obj (op X)) E)

theorem extend_arrow_succ {i j : Fin (n + 1)} (h : i ≤ j) :
    (extend hC X c).arrow (Fin.succ_le_succ_iff.2 h) = c.arrow h :=
  ChainSpace.eq_arrow c (fun _ _ h => (extend hC X c).arrow (Fin.succ_le_succ_iff.2 h))
    (fun _ => (extend hC X c).arrow_self _) (fun _ _ _ _ _ => (extend hC X c).arrow_comp_arrow _ _)
    (fun i => (extend hC X c).arrow_succ i.succ) h

theorem extend_arrow_zero (j : Fin (n + 1)) :
    (extend hC X c).arrow (Fin.zero_le j.succ) = c.1 ≫ c.arrow (Fin.zero_le j) := by
  rw [← (extend hC X c).arrow_comp_arrow (i := 0) (j := Fin.succ 0) (Fin.zero_le _)
    (Fin.succ_le_succ_iff.2 (Fin.zero_le j)), extend_arrow_succ]
  exact congrArg (· ≫ c.arrow (Fin.zero_le j)) ((extend hC X c).arrow_succ 0)

theorem continuous_extend :
    Continuous fun c : ChainSpace ((homWeight hC (𝟭 C)).obj (op X)) E => extend hC X c := by
  refine continuous_const.prodMk (continuous_pi fun i => ?_)
  obtain ⟨_ | i, hi⟩ := i
  · exact continuous_fst
  · exact (continuous_apply (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin n)).comp continuous_snd

/-- The homotopy that moves the simplices over the chains from `X` towards their first vertex. -/
def slide (u : unitInterval) (θ : CoherentFamily ((homWeight hC (𝟭 C)).obj (op X)) F m) :
    CoherentFamily ((homWeight hC (𝟭 C)).obj (op X)) F m :=
  ⟨fun n E => ⟨fun p => θ.1 (n + 1) (consObj X E) (extend hC X p.1, join u p.2), fun _ q =>
      (θ.1 (n + 1) (consObj X E)).prop ⟨fun k => (extend hC X (q k).1, join u (q k).2),
        ((continuous_extend hC).comp (continuous_fst.comp q.continuous)).prodMk
          (continuous_join.comp (continuous_const.prodMk (continuous_snd.comp q.continuous)))⟩⟩,
    fun k n α E c t => by
      change θ.1 (n + 1) (consObj X E) (extend hC X c, join u (stdSimplex.map α t)) =
        (F.map (c.arrow (Fin.le_last (α (Fin.last k))))).f m
          (θ.1 (k + 1) (consObj X (E ∘ α)) (extend hC X (c.comp α), join u t))
      rw [← map_join, θ.2 (k + 1) (n + 1) (consHom α)]
      have h : consObj X E ∘ consHom α = consObj X (E ∘ α) := by
        funext i
        obtain ⟨_ | i, hi⟩ := i <;> rfl
      refine CoherentFamily.map_apply_congr θ h ?_ (fun i => ?_) (join u t)
        ((Category.id_comp _).trans (extend_arrow_succ hC c (Fin.le_last _)).symm)
      · exact (Category.comp_id _).trans
          ((Category.id_comp _).trans ((extend hC X c).arrow_self 0))
      · obtain ⟨_ | i, hi⟩ := i
        · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          exact extend_arrow_zero hC c (α 0)
        · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          exact extend_arrow_succ hC c _⟩

theorem continuous_slide {T : Type} [TopologicalSpace T] {K : CompHaus.{0}}
    {f : T → CoherentFamily ((homWeight hC (𝟭 C)).obj (op X)) F m} (hf : Continuous f)
    (p : C(K, unitInterval)) : Continuous fun x : T × K => slide hC (p x.2) (f x.1) := by
  refine .subtype_mk (continuous_pi fun n => continuous_pi fun E =>
    MapSpace.continuous_iff.2 fun {K'} q => ?_) _
  have h := MapSpace.continuous_iff.1 ((CoherentFamily.continuous_apply (n + 1)
    (consObj X E)).comp hf) (K := .of (K × K'))
    ⟨fun k => (extend hC X (q k.2).1, join (p k.1) (q k.2).2),
      ((continuous_extend hC).comp (continuous_fst.comp (q.continuous.comp continuous_snd))).prodMk
        (continuous_join.comp ((p.continuous.comp continuous_fst).prodMk
          (continuous_snd.comp (q.continuous.comp continuous_snd))))⟩
  exact h.comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem slide_one (θ : CoherentFamily ((homWeight hC (𝟭 C)).obj (op X)) F m) :
    slide hC 1 θ = θ := by
  refine Subtype.ext (funext₂ fun n E => MapSpace.ext fun ⟨c, t⟩ => ?_)
  change θ.1 (n + 1) (consObj X E) (extend hC X c, join 1 t) = θ.1 n E (c, t)
  rw [join_one]
  refine (θ.2 n (n + 1) ⟨Fin.succ, Fin.strictMono_succ.monotone⟩ _ _ t).trans ?_
  refine (CoherentFamily.map_apply_congr θ (E' := E) (c' := c) rfl ?_ (fun i => ?_) t
    (f' := 𝟙 _) ?_).trans (by rw [F.map_id]; rfl)
  · exact (Category.comp_id _).trans ((Category.id_comp _).trans ((extend hC X c).arrow_succ 0))
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (extend_arrow_succ hC c i.castSucc_lt_succ.le).trans (c.arrow_succ i)
  · exact ((Category.comp_id _).trans (eqToHom_refl _ _)).trans
      ((extend hC X c).arrow_self (Fin.last (n + 1))).symm

variable (F X) in
/-- The value of a family at the identity of `X`. -/
def atIdentity : cobarObj ((homWeight hC (𝟭 C)).obj (op X)) F ⟶ F.obj X where
  f m θ := θ.1 0 (fun _ => X) ((𝟙 X, fun i => i.elim0), stdSimplex.vertex 0)
  continuous_f m := by
    have h := MapSpace.continuous_iff.1 (CoherentFamily.continuous_apply (m := m) (F := F)
      (G := (homWeight hC (𝟭 C)).obj (op X)) 0 (fun _ => X)) (K := .of PUnit)
      (.const _ ((𝟙 X, fun i => i.elim0), stdSimplex.vertex 0))
    exact h.comp (continuous_id.prodMk (continuous_const (y := PUnit.unit)))
  f_base _ := rfl
  f_act _ _ _ := rfl
  f_σ _ _ _ _ _ _ := rfl
  f_μ _ _ _ _ _ _ := rfl
  f_ι := rfl

theorem slide_zero (θ : CoherentFamily ((homWeight hC (𝟭 C)).obj (op X)) F m) {n : ℕ}
    (E : Fin (n + 1) → C) (c : ChainSpace ((homWeight hC (𝟭 C)).obj (op X)) E)
    (t : stdSimplex ℝ (Fin (n + 1))) : (slide hC 0 θ).1 n E (c, t) =
      (F.map (c.1 ≫ c.arrow (Fin.zero_le (Fin.last n)))).f m ((atIdentity hC F X).f m θ) := by
  change θ.1 (n + 1) (consObj X E) (extend hC X c, join 0 t) = _
  rw [join_zero]
  have h : stdSimplex.vertex 0 = stdSimplex.map (OrderHom.const (Fin (0 + 1)) (0 : Fin (n + 1 + 1)))
      (stdSimplex.vertex (S := ℝ) 0) :=
    (stdSimplex.map_vertex (OrderHom.const (Fin (0 + 1)) (0 : Fin (n + 1 + 1))) 0).symm
  rw [h]
  refine (θ.2 0 (n + 1) (OrderHom.const _ 0) _ _ _).trans ?_
  refine CoherentFamily.map_apply_congr θ (E' := fun _ => X) rfl ?_ (fun i => i.elim0) _ ?_
  · exact (Category.comp_id _).trans ((Category.id_comp _).trans ((extend hC X c).arrow_self 0))
  · exact (Category.id_comp _).trans (extend_arrow_zero hC c (Fin.last n)).symm

variable (F X) in
/-- The sliding, as a map to the ring spectrum of paths. -/
def slideHom : cobarObj ((homWeight hC (𝟭 C)).obj (op X)) F ⟶
    functionRingObj (cobarObj ((homWeight hC (𝟭 C)).obj (op X)) F) unitInterval where
  f _ θ := ⟨fun u => slide hC u θ, fun _ p =>
    (continuous_slide hC (continuous_const (X := PUnit) (y := θ)) p).comp
      ((continuous_const (y := PUnit.unit)).prodMk continuous_id)⟩
  continuous_f _ := MapSpace.continuous_iff.2 fun p => continuous_slide hC continuous_id p
  f_base _ := rfl
  f_act _ _ _ := rfl
  f_σ _ _ _ _ _ _ := rfl
  f_μ _ _ _ _ _ _ := rfl
  f_ι := rfl

variable (hF : ∀ X Y : C, Continuous fun f : X ⟶ Y => F.map f)

include hF in
/-- The maps of `C` act continuously on compactly generated values of a continuous functor. -/
theorem continuous_map_f {X Y : C} [CompactlyGeneratedSpace ((F.obj X).X m)] {K : CompHaus.{0}}
    {g : K → (X ⟶ Y)} (hg : Continuous g) :
    Continuous fun p : (F.obj X).X m × K => (F.map (g p.2)).f m p.1 := by
  have h : Continuous fun k => (⟨(F.map (g k)).f m,
      ((F.map (g k)).continuous_f m).continuousGeneratedBy⟩ :
        MapSpace ((F.obj X).X m) ((F.obj Y).X m)) :=
    (continuous_apply m).comp (continuous_induced_dom.comp ((hF X Y).comp hg))
  have h' (y : (F.obj X).X m) : Continuous fun k => (F.map (g k)).f m y :=
    (MapSpace.continuous_iff.1 h (K := .of PUnit) (.const _ y)).comp
      (continuous_id.prodMk (continuous_const (y := PUnit.unit)))
  refine ContinuousMap.continuous_uncurry_of_continuous (X := (F.obj X).X m)
    ⟨fun y => ⟨fun k => (F.map (g k)).f m y, h' y⟩, ?_⟩
  refine continuous_from_uCompactlyGeneratedSpace _ fun S q => ?_
  exact ContinuousMap.continuous_of_continuous_uncurry _
    ((MapSpace.continuous_iff.1 h q).comp continuous_swap)

include hF in
theorem continuous_arrow_apply [CompactlyGeneratedSpace ((F.obj X).X m)] {K : CompHaus.{0}}
    (q : C(K, ChainSpace ((homWeight hC (𝟭 C)).obj (op X)) E × stdSimplex ℝ (Fin (n + 1)))) :
    Continuous fun p : (F.obj X).X m × K =>
      (F.map ((q p.2).1.1 ≫ (q p.2).1.arrow (Fin.zero_le (Fin.last n)))).f m p.1 :=
  continuous_map_f hF (g := fun k => (q k).1.1 ≫ (q k).1.arrow (Fin.zero_le (Fin.last n)))
    ((hC _ _ _).comp ((continuous_fst.comp (continuous_fst.comp q.continuous)).prodMk
      ((ChainSpace.continuous_arrow hC _).comp (continuous_fst.comp q.continuous))))

/-- The families that are constant on the simplices: the image of `F X` along the maps from `X`. -/
def constantFamily [∀ X m, CompactlyGeneratedSpace ((F.obj X).X m)] :
    F ⟶ homotopyRightKan hC (𝟭 C) F where
  app X :=
    { f m y := ⟨fun n E => ⟨fun p =>
          (F.map (p.1.1 ≫ p.1.arrow (Fin.zero_le (Fin.last n)))).f m y, fun _ q =>
            (continuous_arrow_apply hC hF q).comp (continuous_const.prodMk continuous_id)⟩,
        fun k n α E c t => by
          change (F.map (c.1 ≫ c.arrow (Fin.zero_le (Fin.last n)))).f m y =
            (F.map ((c.comp α).1 ≫ (c.comp α).arrow (Fin.zero_le (Fin.last k))) ≫
              F.map (c.arrow (Fin.le_last (α (Fin.last k))))).f m y
          rw [← F.map_comp]
          refine congrArg (fun f => (F.map f).f m y) ?_
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          refine Eq.trans ?_ (Category.assoc c.1 (c.arrow (Fin.zero_le (α 0))) _).symm
          rw [c.comp_arrow α, c.arrow_comp_arrow, c.arrow_comp_arrow]⟩
      continuous_f m := .subtype_mk (continuous_pi fun n => continuous_pi fun E =>
        MapSpace.continuous_iff.2 fun q => continuous_arrow_apply hC hF q) _
      f_base m := Subtype.ext (funext₂ fun n E => MapSpace.ext fun _ => (F.map _).f_base m)
      f_act m g y := Subtype.ext (funext₂ fun n E => MapSpace.ext fun _ => (F.map _).f_act m g y)
      f_σ m n k h y v :=
        Subtype.ext (funext₂ fun n E => MapSpace.ext fun _ => (F.map _).f_σ m _ k h y v)
      f_μ m n k h x y :=
        Subtype.ext (funext₂ fun n E => MapSpace.ext fun _ => (F.map _).f_μ m _ k h x y)
      f_ι := Subtype.ext (funext₂ fun n E => MapSpace.ext fun _ => (F.map _).f_ι) }
  naturality X Y g := orthogonalRing_hom_ext fun m y => Subtype.ext (funext₂ fun n E =>
    MapSpace.ext fun ⟨c, _⟩ => congrArg (fun φ => φ.f m y) ((F.map_comp g _).symm.trans
      (congrArg F.map (Category.assoc g c.1 (c.arrow (Fin.zero_le (Fin.last n)))).symm)))

/-- Two maps of ring spectra are homotopic: a map to the ring spectrum of paths joins them. -/
def IsHomotopic {A B : OrthogonalRing} (φ ψ : A ⟶ B) : Prop :=
  ∃ h : A ⟶ functionRingObj B unitInterval, ∀ m x,
    (show MapSpace unitInterval (B.X m) from h.f m x) 0 = φ.f m x ∧
      (show MapSpace unitInterval (B.X m) from h.f m x) 1 = ψ.f m x

/-- The map embeds `A` as a deformation retract of `B`. -/
def IsDeformationRetract {A B : OrthogonalRing} (s : A ⟶ B) : Prop :=
  ∃ r : B ⟶ A, s ≫ r = 𝟙 A ∧ IsHomotopic (r ≫ s) (𝟙 B)

theorem IsDeformationRetract.comp_iso {A B B' : OrthogonalRing} {s : A ⟶ B}
    (hs : IsDeformationRetract s) (e : B ≅ B') : IsDeformationRetract (s ≫ e.hom) := by
  obtain ⟨r, h₁, h, h₂⟩ := hs
  refine ⟨e.inv ≫ r, by simp [h₁], e.inv ≫ h ≫ (functionRing.map e.hom).app (op (.of unitInterval)),
    fun m x => ⟨congrArg (e.hom.f m) (h₂ m (e.inv.f m x)).1,
      (congrArg (e.hom.f m) (h₂ m (e.inv.f m x)).2).trans
        (congrArg (fun φ => φ.f m x) e.inv_hom_id)⟩⟩

theorem isDeformationRetract_constantFamily [∀ X m, CompactlyGeneratedSpace ((F.obj X).X m)]
    (X : C) : IsDeformationRetract ((constantFamily hC hF).app X) := by
  refine ⟨atIdentity hC F X, orthogonalRing_hom_ext fun m y => ?_, slideHom hC F X, fun m θ =>
    ⟨Subtype.ext (funext₂ fun n E => MapSpace.ext fun ⟨c, t⟩ => slide_zero hC θ E c t),
      slide_one hC θ⟩⟩
  let c : ChainSpace ((homWeight hC (𝟭 C)).obj (op X)) (fun _ : Fin 1 => X) :=
    (𝟙 X, fun i => i.elim0)
  have h : 𝟙 X ≫ c.arrow (Fin.zero_le (Fin.last 0)) = 𝟙 X :=
    (Category.id_comp _).trans (c.arrow_self 0)
  exact (congrArg (fun f => (F.map f).f m y) h).trans (by rw [F.map_id])

variable {D : Type*} [Category.{0} D] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
  (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) (K : C ⥤ D)
  (hK : ∀ X Y : C, IsHomeomorph fun f : X ⟶ Y => K.map f)

include hD hK in
theorem continuous_comp_of_isHomeomorph (X Y Z : C) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 :=
  (hK X Z).isEmbedding.continuous_iff.2 (((hD _ _ _).comp
    (((hK X Y).continuous.comp continuous_fst).prodMk
      ((hK Y Z).continuous.comp continuous_snd))).congr fun _ => (K.map_comp _ _).symm)

/-- The homeomorphisms `C(X, Y) → D(K X, K Y)`. -/
def weightIso (X : C) : (homWeight (continuous_comp_of_isHomeomorph hD K hK) (𝟭 C)).obj (op X) ≅
    (homWeight hD K).obj (op (K.obj X)) :=
  NatIso.ofComponents (fun Y => TopCat.isoOfHomeo (X := .of (X ⟶ Y)) (Y := .of (K.obj X ⟶ K.obj Y))
    ((hK X Y).homeomorph _)) fun f => TopCat.hom_ext (ContinuousMap.ext fun g => K.map_comp g f)

include hF hK in
/-- **The Kan extension extends the functor**: if `K` is a homeomorphism on the spaces of maps, then
`F X` is a deformation retract of the value of the Kan extension at `K X`, naturally in `X`. -/
theorem exists_extension [∀ X m, CompactlyGeneratedSpace ((F.obj X).X m)] :
    ∃ s : F ⟶ K ⋙ homotopyRightKan hD K F, ∀ X, IsDeformationRetract (s.app X) := by
  let e : K ⋙ (homWeight hD K).rightOp ≅
      (homWeight (continuous_comp_of_isHomeomorph hD K hK) (𝟭 C)).rightOp :=
    NatIso.ofComponents (fun X => (weightIso hD K hK X).op) fun g => congrArg Quiver.Hom.op
      (NatTrans.ext (funext fun Y => TopCat.hom_ext (ContinuousMap.ext fun f =>
        (K.map_comp g f).symm)))
  exact ⟨constantFamily _ hF ≫ (Functor.isoWhiskerRight e (cobar F)).inv, fun X =>
    (isDeformationRetract_constantFamily _ hF X).comp_iso
      ((Functor.isoWhiskerRight e (cobar F)).symm.app X)⟩

end Extension

/-! ### Categories with one map -/

section Point

variable [∀ X Y : SingleObj PUnit.{1}, TopologicalSpace (X ⟶ Y)]

omit [∀ X Y : SingleObj PUnit.{1}, TopologicalSpace (X ⟶ Y)] in
theorem map_f_eq (F : SingleObj PUnit.{1} ⥤ OrthogonalRing) {X Y : SingleObj PUnit.{1}} (f : X ⟶ Y)
    {m : ℕ} (y : (F.obj X).X m) : (F.map f).f m y = (show (F.obj Y).X m from y) :=
  congrArg (fun φ => φ.f m y) (show F.map (show X ⟶ X from f) = 𝟙 _ from F.map_id X)

omit [∀ X Y : SingleObj PUnit.{1}, TopologicalSpace (X ⟶ Y)] in
theorem map_apply_eq (G : SingleObj PUnit.{1} ⥤ TopCat.{0}) {X Y : SingleObj PUnit.{1}} (f : X ⟶ Y)
    (y : G.obj X) : G.map f y = (show G.obj Y from y) :=
  congrArg (fun φ => φ y) (show G.map (show X ⟶ X from f) = 𝟙 _ from G.map_id X)

/-- If `C` has one map, the cobar construction is a ring spectrum of functions. -/
def pointIso (G : SingleObj PUnit.{1} ⥤ TopCat.{0}) (F : SingleObj PUnit.{1} ⥤ OrthogonalRing) :
    cobarObj G F ≅
      functionRingObj (F.obj (SingleObj.star PUnit)) (G.obj (SingleObj.star PUnit)) where
  hom :=
    { f m θ := ⟨fun x => θ.1 0 (fun _ => SingleObj.star PUnit)
          ((x, fun i => i.elim0), stdSimplex.vertex 0), fun _ q =>
        (θ.1 0 (fun _ => SingleObj.star PUnit)).prop
          ⟨fun k => ((q k, fun i => i.elim0), stdSimplex.vertex 0),
            (q.continuous.prodMk continuous_const).prodMk continuous_const⟩⟩
      continuous_f m := MapSpace.continuous_iff.2 fun q =>
        MapSpace.continuous_iff.1 (CoherentFamily.continuous_apply (G := G) (F := F) (m := m) 0
          (fun _ => SingleObj.star PUnit)) ⟨fun k => ((q k, fun i => i.elim0), stdSimplex.vertex 0),
            (q.continuous.prodMk continuous_const).prodMk continuous_const⟩
      f_base _ := rfl
      f_act _ _ _ := rfl
      f_σ _ _ _ _ _ _ := rfl
      f_μ _ _ _ _ _ _ := rfl
      f_ι := rfl }
  inv :=
    { f m g := ⟨fun n E => ⟨fun p => (show MapSpace _ _ from g) p.1.1, fun _ q =>
          (show MapSpace _ _ from g).prop ⟨fun k => (q k).1.1,
            continuous_fst.comp (continuous_fst.comp q.continuous)⟩⟩,
        fun k n α E c t => (congrArg (show MapSpace _ _ from g) (map_apply_eq G _ c.1).symm).trans
          (map_f_eq F _ _).symm⟩
      continuous_f m := .subtype_mk (continuous_pi fun n => continuous_pi fun E =>
        MapSpace.continuous_iff.2 fun q => MapSpace.continuous_iff.1 continuous_id
          ⟨fun k => (q k).1.1, continuous_fst.comp (continuous_fst.comp q.continuous)⟩) _
      f_base _ := rfl
      f_act _ _ _ := rfl
      f_σ _ _ _ _ _ _ := rfl
      f_μ _ _ _ _ _ _ := rfl
      f_ι := rfl }
  hom_inv_id := orthogonalRing_hom_ext fun m θ => Subtype.ext (funext₂ fun n E =>
    MapSpace.ext fun ⟨c, t⟩ => by
      have h := θ.2 n 0 (OrderHom.const _ 0) (fun _ => SingleObj.star PUnit)
        (c.1, fun i => i.elim0) t
      rw [map_f_eq, show stdSimplex.map (OrderHom.const (Fin (n + 1)) (0 : Fin 1)) t =
        stdSimplex.vertex (S := ℝ) 0 from Subsingleton.elim _ _] at h
      exact h.trans (congrArg (fun c => θ.1 n E (c, t)) (Prod.ext (map_apply_eq G _ c.1) rfl)))
  inv_hom_id := rfl

/-- The Kan extension along the inclusion of an object `K` consists of the ring spectra of the
functions on the spaces `D(d, K)`. -/
theorem nonempty_iso_functionRing {D : Type*} [Category.{0} D] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
    (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    (K : SingleObj PUnit.{1} ⥤ D) (F : SingleObj PUnit.{1} ⥤ OrthogonalRing) (d : D) :
    Nonempty ((homotopyRightKan hD K F).obj d ≅
      functionRingObj (F.obj (SingleObj.star PUnit)) (d ⟶ K.obj (SingleObj.star PUnit))) :=
  ⟨pointIso ((homWeight hD K).obj (op d)) F⟩

end Point

/-- The Kan extension has one point at an object without maps to the objects `K X`. -/
theorem subsingleton_of_isEmpty {D : Type*} [Category.{0} D] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
    (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) (K : C ⥤ D)
    (F : C ⥤ OrthogonalRing) (d : D) (hd : ∀ X, IsEmpty (d ⟶ K.obj X)) (m : ℕ) :
    Subsingleton (((homotopyRightKan hD K F).obj d).X m) :=
  ⟨fun _ _ => Subtype.ext (funext₂ fun _ E => MapSpace.ext fun p => (hd (E 0)).elim p.1.1)⟩

/-! ### Ordinary categories -/

section Ordinary

variable (F : C ⥤ OrthogonalRing) {m n : ℕ}

/-- The `m`-th space of a ring spectrum. -/
def levelSpace (m : ℕ) : OrthogonalRing ⥤ TopCat.{0} where
  obj A := TopCat.of (A.X m)
  map φ := TopCat.ofHom ⟨φ.f m, φ.continuous_f m⟩

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- A functor from `0 < 1 < ⋯ < n` as a chain. -/
def chainOf (S : ComposableArrows C n) : ChainSpace (pointWeight C) S.obj :=
  (PUnit.unit, fun i => S.map (homOfLE i.castSucc_lt_succ.le))

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem chainOf_arrow (S : ComposableArrows C n) {i j : Fin (n + 1)} (h : i ≤ j) :
    (chainOf S).arrow h = S.map (homOfLE h) :=
  ((chainOf S).eq_arrow (fun _ _ h => S.map (homOfLE h)) (fun _ => S.map_id _)
    (fun _ _ _ _ _ => (S.map_comp _ _).symm) (fun _ => rfl) h).symm

/-- The point of the homotopy limit of spaces that belongs to a family. -/
def toHolim (θ : CoherentFamily (pointWeight C) F m) : HolimPoints (F ⋙ levelSpace m) :=
  ⟨fun n S => ⟨fun t => θ.1 n S.obj (chainOf S, t),
      (θ.1 n S.obj).prop (i := .of (stdSimplex ℝ (Fin (n + 1))))
        ⟨fun t => (chainOf S, t), continuous_const.prodMk continuous_id⟩⟩, fun k n α S t => by
    refine (θ.2 k n α S.obj (chainOf S) t).trans ?_
    have h : (chainOf S).comp α = chainOf (α.monotone.functor ⋙ S) :=
      Prod.ext rfl (funext fun i => chainOf_arrow S _)
    rw [h, chainOf_arrow]
    rfl⟩

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- The value of a point of the homotopy limit at a chain. -/
def evalChain {E : Fin (n + 1) → C} (θ : HolimPoints (F ⋙ levelSpace m))
    (c : ChainSpace (pointWeight C) E) (t : stdSimplex ℝ (Fin (n + 1))) :
    (F.obj (E (Fin.last n))).X m :=
  θ.1 n (.mkOfObjOfMapSucc E c.2) t

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem evalChain_eq (θ : HolimPoints (F ⋙ levelSpace m)) (S : ComposableArrows C n)
    (c : ChainSpace (pointWeight C) S.obj)
    (hc : ∀ i : Fin n, c.2 i = S.map (homOfLE i.castSucc_lt_succ.le))
    (t : stdSimplex ℝ (Fin (n + 1))) : evalChain F θ c t = θ.1 n S t := by
  have h : ComposableArrows.mkOfObjOfMapSucc S.obj c.2 = S :=
    ComposableArrows.ext (fun _ => rfl) fun i hi =>
      ((ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi).trans (hc ⟨i, hi⟩)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact eq_of_heq (congr_arg_heq (fun S => θ.1 n S t) h)

variable [∀ X Y : C, DiscreteTopology (X ⟶ Y)]

theorem continuous_evalChain (E : Fin (n + 1) → C) :
    Continuous fun p : ChainSpace (pointWeight C) E × HolimPoints (F ⋙ levelSpace m) ×
      stdSimplex ℝ (Fin (n + 1)) => evalChain F p.2.1 p.1 p.2.2 := by
  have : DiscreteTopology ((pointWeight C).obj (E 0)) := inferInstanceAs (DiscreteTopology PUnit)
  refine continuous_prod_of_discrete_left.2 fun c => ?_
  have h : Continuous fun p : HolimPoints (F ⋙ levelSpace m) × stdSimplex ℝ (Fin (n + 1)) =>
      p.1.1 n (.mkOfObjOfMapSucc E c.2) :=
    (continuous_apply (ComposableArrows.mkOfObjOfMapSucc E c.2)).comp ((continuous_apply n).comp
      (continuous_subtype_val.comp continuous_fst))
  exact h.eval continuous_snd

/-- The families of an ordinary category are the points of the homotopy limit. -/
def homeomorphHolimPoints :
    CoherentFamily (pointWeight C) F m ≃ₜ HolimPoints (F ⋙ levelSpace m) where
  toFun := toHolim F
  invFun θ := ⟨fun n E => ⟨fun p => evalChain F θ p.1 p.2, fun _ q =>
      (continuous_evalChain F E).comp ((continuous_fst.comp q.continuous).prodMk
        (continuous_const.prodMk (continuous_snd.comp q.continuous)))⟩, fun k n α E c t =>
    (θ.2 k n α (.mkOfObjOfMapSucc E c.2) t).trans
      (congrArg ((F.map (c.arrow (Fin.le_last (α (Fin.last k))))).f m) (evalChain_eq F θ
        (α.monotone.functor ⋙ ComposableArrows.mkOfObjOfMapSucc E c.2) (c.comp α)
          (fun _ => rfl) t).symm)⟩
  left_inv θ := Subtype.ext (funext₂ fun n E => MapSpace.ext fun ⟨c, t⟩ =>
    congrArg (fun c => θ.1 n E (c, t)) (Prod.ext rfl (funext fun i => c.arrow_succ i)))
  right_inv θ := Subtype.ext (funext₂ fun n S => ContinuousMap.ext fun t =>
    evalChain_eq F θ S (chainOf S) (fun _ => rfl) t)
  continuous_toFun := by
    refine .subtype_mk (continuous_pi fun n => continuous_pi fun S =>
      ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact MapSpace.continuous_iff.1 (CoherentFamily.continuous_apply n S.obj)
      (K := .of (stdSimplex ℝ (Fin (n + 1))))
      ⟨fun t => (chainOf S, t), continuous_const.prodMk continuous_id⟩
  continuous_invFun := .subtype_mk (continuous_pi fun n => continuous_pi fun E =>
    MapSpace.continuous_iff.2 fun q => (continuous_evalChain F E).comp
      ((continuous_fst.comp (q.continuous.comp continuous_snd)).prodMk
        (continuous_fst.prodMk (continuous_snd.comp (q.continuous.comp continuous_snd))))) _

/-- For an ordinary category the homotopy limit of ring spectra consists of the homotopy limits of
spaces. -/
theorem nonempty_homeomorph_holim (m : ℕ) :
    Nonempty (((cobar F).obj (op (pointWeight C))).X m ≃ₜ TopCat.holim (F ⋙ levelSpace m)) :=
  ⟨(homeomorphHolimPoints F).trans (holimHomeomorph (F ⋙ levelSpace m)).symm⟩

end Ordinary

/-! ### A category with a space of maps between two objects -/

section Suspension

open Ends

variable {L : Type} [TopologicalSpace L] (A : OrthogonalRing) {m n : ℕ}

/-- The chain that consists of one point of `L`. -/
def pairChain (f : L) : ChainSpace (pointWeight (Ends L)) (pairObj (L := L)) :=
  (PUnit.unit, fun | 0 => f)

/-- The chain that consists of one object. -/
def objectChain (x : Ends L) : ChainSpace (pointWeight (Ends L)) fun _ : Fin 1 => x :=
  (PUnit.unit, fun i => i.elim0)

theorem continuous_pairChain : Continuous (pairChain (L := L)) :=
  continuous_const.prodMk (continuous_pi fun | 0 => continuous_id)

omit [TopologicalSpace L] in
theorem point_pairChain (f : L) {i j : Fin 2} (h : i ≤ j) (hx : pairObj (L := L) i = source)
    (hy : pairObj (L := L) j = target) : point ((pairChain f).arrow h) hx hy = f := by
  fin_cases i
  · fin_cases j
    · exact nomatch hy
    · exact (pairChain f).arrow_succ 0
  · exact nomatch hx

/-- The coherent family that belongs to paths between two points. -/
def family (x : SuspensionMap L (A.X m)) :
    CoherentFamily (pointWeight (Ends L)) ((Functor.const _).obj A) m :=
  ⟨fun n E => ⟨fun y => value x.1.1 x.1.2.1 x.1.2.2 (y.1.arrow (Fin.zero_le (Fin.last n)))
      (height E y.2), fun _ k => (continuous_value
        ((ChainSpace.continuous_arrow continuous_comp _).comp (continuous_fst.comp k.continuous))
        ((continuous_height E).comp (continuous_snd.comp k.continuous))).comp
          (continuous_const.prodMk continuous_id)⟩, fun k n α E c t => by
    change value x.1.1 x.1.2.1 x.1.2.2 (c.arrow (Fin.zero_le (Fin.last n)))
      (height E (stdSimplex.map α t)) = value x.1.1 x.1.2.1 x.1.2.2
        ((c.comp α).arrow (Fin.zero_le (Fin.last k))) (height (E ∘ α) t)
    rw [height_map, ← value_comp (fun f => (x.2 f).1) (fun f => (x.2 f).2)
      (c.arrow (Fin.zero_le (α 0))) ((c.comp α).arrow (Fin.zero_le (Fin.last k)))
        (c.arrow (Fin.le_last (α (Fin.last k))))]
    · rw [c.comp_arrow α, c.arrow_comp_arrow, c.arrow_comp_arrow]
    · exact fun h => height_eq_one (fun i => eq_target ((c.comp α).arrow (Fin.zero_le i)) h) t
    · exact fun h => height_eq_zero (fun i => eq_source ((c.comp α).arrow (Fin.le_last i)) h) t⟩

variable {A} (θ : CoherentFamily (pointWeight (Ends L)) ((Functor.const _).obj A) m)
  {E : Fin (n + 1) → Ends L} (c : ChainSpace (pointWeight (Ends L)) E)
  (t : stdSimplex ℝ (Fin (n + 1)))

/-- Over a chain from `source` to `target` a family is determined by its values over the points of
`L`. -/
theorem eq_of_chain (h₀ : E 0 = source) (h₁ : E (Fin.last n) = target) : θ.1 n E (c, t) =
    θ.1 1 pairObj (pairChain (point (c.arrow (Fin.zero_le _)) h₀ h₁), edge (height E t)) := by
  let α : Fin (n + 1) →o Fin 2 := ⟨level ∘ E, fun i j h => level_monotone (c.arrow h)⟩
  rw [← map_level]
  refine Eq.trans ?_ (θ.2 n 1 α pairObj _ t).symm
  have h : E = pairObj ∘ α := funext fun i => (pairObj_level (E i)).symm
  refine CoherentFamily.map_apply_congr θ h rfl (fun i => hom_ext fun hx hy => ?_) t (f := 𝟙 _)
    (f' := eqToHom (congrFun h _).symm) (by simp)
  rw [point_comp_eqToHom, point_eqToHom_comp, ← c.arrow_succ,
    ← point_comp (c.arrow (Fin.zero_le i.castSucc)) _ (c.arrow (Fin.le_last i.succ))]
  refine Eq.trans ?_ (point_pairChain _ _ _ _).symm
  simp only [c.arrow_comp_arrow]

/-- Over a chain of identities a family is constant. -/
theorem eq_of_object {x : Ends L} (hE : ∀ i, E i = x) :
    θ.1 n E (c, t) = θ.1 0 (fun _ => x) (objectChain x, stdSimplex.vertex 0) := by
  rw [← show stdSimplex.map (OrderHom.const (Fin (n + 1)) (0 : Fin 1)) t =
    stdSimplex.vertex (S := ℝ) 0 from Subsingleton.elim _ _]
  refine Eq.trans ?_ (θ.2 n 0 (OrderHom.const _ 0) (fun _ => x) _ t).symm
  have h : E = (fun _ : Fin 1 => x) ∘ OrderHom.const (Fin (n + 1)) (0 : Fin 1) := funext hE
  refine CoherentFamily.map_apply_congr θ h rfl (fun i => hom_ext fun hx hy => ?_) t (f := 𝟙 _)
    (f' := eqToHom (congrFun h _).symm) (by simp)
  have h' : source = target := ((hE i.castSucc).symm.trans hx).symm.trans hy
  exact nomatch h'

theorem eq_of_vertex (f : L) (i : Fin 2) : θ.1 1 pairObj (pairChain f, stdSimplex.vertex i) =
    θ.1 0 (fun _ => pairObj i) (objectChain _, stdSimplex.vertex 0) := by
  rw [← show stdSimplex.map (OrderHom.const (Fin 1) i) (stdSimplex.vertex 0) =
    stdSimplex.vertex (S := ℝ) i from stdSimplex.map_vertex _ _]
  refine (θ.2 0 1 (OrderHom.const _ i) pairObj _ _).trans ?_
  exact congrArg (fun c => θ.1 0 (fun _ => pairObj i) (c, stdSimplex.vertex 0))
    (Prod.ext rfl (funext fun i => i.elim0))

variable (L A m) in
/-- The homeomorphism from the families to the maps from the suspension of `L`. -/
def homeomorphSuspensionMap : CoherentFamily (pointWeight (Ends L)) ((Functor.const _).obj A) m ≃ₜ
    SuspensionMap L (A.X m) where
  toFun θ := ⟨(⟨fun x => θ.1 1 pairObj (pairChain x.1, edge x.2), fun _ q =>
      (θ.1 1 pairObj).prop ⟨fun k => (pairChain (q k).1, edge (q k).2),
        (continuous_pairChain.comp (continuous_fst.comp q.continuous)).prodMk
          (continuous_edge.comp (continuous_snd.comp q.continuous))⟩⟩,
      θ.1 0 (fun _ => source) (objectChain source, stdSimplex.vertex 0),
      θ.1 0 (fun _ => target) (objectChain target, stdSimplex.vertex 0)), fun f =>
    ⟨(congrArg (fun t => θ.1 1 pairObj (pairChain f, t)) edge_zero).trans (eq_of_vertex θ f 0),
      (congrArg (fun t => θ.1 1 pairObj (pairChain f, t)) edge_one).trans (eq_of_vertex θ f 1)⟩⟩
  invFun := family A
  left_inv θ := by
    refine Subtype.ext (funext₂ fun n E => MapSpace.ext fun ⟨c, t⟩ => ?_)
    cases h₁ : E (Fin.last n) with
    | source =>
      exact (value_eq_left _ h₁ _).trans
        (eq_of_object θ c t fun i => eq_source (c.arrow (Fin.le_last i)) h₁).symm
    | target =>
      cases h₀ : E 0 with
      | source => exact (value_eq_apply _ h₀ h₁ _).trans (eq_of_chain θ c t h₀ h₁).symm
      | target =>
        exact (value_eq_right _ h₀ _).trans
          (eq_of_object θ c t fun i => eq_target (c.arrow (Fin.zero_le i)) h₀).symm
  right_inv x := by
    refine Subtype.ext (Prod.ext (MapSpace.ext fun ⟨f, s⟩ => ?_) rfl)
    refine (value_eq_apply (p := x.1.2.1) (q := x.1.2.2)
      ((pairChain f).arrow (Fin.zero_le (Fin.last 1))) rfl rfl _).trans ?_
    exact congrArg (fun y => x.1.1 y) (Prod.ext
      (point_pairChain f (Fin.zero_le (Fin.last 1)) rfl rfl) (height_pairObj s))
  continuous_toFun := by
    have h (x : Ends L) := MapSpace.continuous_iff.1 (CoherentFamily.continuous_apply (m := m)
      (G := pointWeight (Ends L)) (F := (Functor.const _).obj A) 0 fun _ => x)
        (K := .of PUnit) (.const _ (objectChain x, stdSimplex.vertex 0))
    refine .subtype_mk (.prodMk (MapSpace.continuous_iff.2 fun q => ?_) (.prodMk
      ((h source).comp (continuous_id.prodMk (continuous_const (y := PUnit.unit))))
      ((h target).comp (continuous_id.prodMk (continuous_const (y := PUnit.unit)))))) _
    exact MapSpace.continuous_iff.1 (CoherentFamily.continuous_apply 1 pairObj)
      ⟨fun k => (pairChain (q k).1, edge (q k).2),
        (continuous_pairChain.comp (continuous_fst.comp q.continuous)).prodMk
          (continuous_edge.comp (continuous_snd.comp q.continuous))⟩
  continuous_invFun := .subtype_mk (continuous_pi fun n => continuous_pi fun E =>
    MapSpace.continuous_iff.2 fun q => continuous_value
      ((ChainSpace.continuous_arrow continuous_comp _).comp (continuous_fst.comp q.continuous))
      ((continuous_height E).comp (continuous_snd.comp q.continuous))) _

/-- **A homotopy limit over a category with a space of maps.** The homotopy limit of the constant
functor with value `A` on the category `Ends L` consists of the maps from the suspension of `L`: the
paths over the points of `L` depend continuously on the point, and they have common ends. -/
theorem nonempty_homeomorph_suspensionMap (L : Type) [TopologicalSpace L] (A : OrthogonalRing)
    (m : ℕ) : Nonempty (((cobar ((Functor.const (Ends L)).obj A)).obj (op (pointWeight _))).X m ≃ₜ
      SuspensionMap L (A.X m)) :=
  ⟨homeomorphSuspensionMap L A m⟩

end Suspension

end HomotopyKan

end ComplementaryLemmas

end
