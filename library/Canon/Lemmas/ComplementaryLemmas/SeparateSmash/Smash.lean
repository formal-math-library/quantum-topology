import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.Basic

/-!
# The smash product of separate continuity

The smash product `M ∧ N` of based spaces with the finest topology in which all slices
`m ↦ m ∧ n` and `n ↦ m ∧ n` are continuous: maps out of it are the functions of two variables that
are continuous in each. It is associative and commutative with unit `S⁰`, and `− ∧ N` has the right
adjoint `F(N, −)` of based continuous maps with pointwise convergence, for all based spaces.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree Opposite Topology

noncomputable section

namespace ComplementaryLemmas.SeparateSmash

/-- The relation on `M × N` that identifies all pairs with a base point in them. -/
def SmRel (M N : Space) (p q : car M × car N) : Prop :=
  (p.1 = pt M ∨ p.2 = pt N) ∧ (q.1 = pt M ∨ q.2 = pt N)

/-- The set `M ∧ N = M × N / M ∨ N`. -/
def SmPt (M N : Space) : Type := Quot (SmRel M N)

/-- The point `m ∧ n`. -/
def sm {M N : Space} (m : car M) (n : car N) : SmPt M N := Quot.mk _ (m, n)

/-- `* ∧ n` is the base point. -/
theorem sm_pt_left {M N : Space} (n : car N) : (sm (pt M) n : SmPt M N) = sm (pt M) (pt N) :=
  Quot.sound ⟨.inl rfl, .inl rfl⟩

/-- `m ∧ *` is the base point. -/
theorem sm_pt_right {M N : Space} (m : car M) : (sm m (pt N) : SmPt M N) = sm (pt M) (pt N) :=
  Quot.sound ⟨.inr rfl, .inl rfl⟩

/-- The function out of `M ∧ N` of a function of two variables that is constant as soon as one of
them is the base point. -/
def smDesc {M N : Space} {Z : Type} (g : car M → car N → Z)
    (h₁ : ∀ n, g (pt M) n = g (pt M) (pt N)) (h₂ : ∀ m, g m (pt N) = g (pt M) (pt N)) :
    SmPt M N → Z :=
  Quot.lift (fun p => g p.1 p.2) (by
    have : ∀ p : car M × car N, p.1 = pt M ∨ p.2 = pt N → g p.1 p.2 = g (pt M) (pt N) := by
      rintro ⟨m, n⟩ (h | h)
      · obtain rfl : m = pt M := h
        exact h₁ n
      · obtain rfl : n = pt N := h
        exact h₂ m
    rintro p q ⟨hp, hq⟩
    exact (this p hp).trans (this q hq).symm)

/-- The value of `smDesc g` at `m ∧ n` is `g m n`. -/
@[simp] theorem smDesc_sm {M N : Space} {Z : Type} (g : car M → car N → Z) (h₁) (h₂) (m : car M)
    (n : car N) : smDesc g h₁ h₂ (sm m n) = g m n := rfl

/-- Every point of `M ∧ N` is of the form `m ∧ n`. -/
theorem SmPt.ind {M N : Space} {p : SmPt M N → Prop} (h : ∀ m n, p (sm m n)) (x) : p x :=
  Quot.ind (fun y => h y.1 y.2) x

/-- The topology of the smash product: the finest one in which all slices `m ↦ m ∧ n` and
`n ↦ m ∧ n` are continuous. -/
instance (M N : Space) : TopologicalSpace (SmPt M N) :=
  (⨆ n : car N, .coinduced (fun m : car M => sm m n) inferInstance) ⊔
    ⨆ m : car M, .coinduced (fun n : car N => sm m n) inferInstance

/-- A map out of the smash product is continuous when it is so in each variable. -/
theorem continuous_smPt_iff {M N : Space} {Y : Type} [TopologicalSpace Y] {g : SmPt M N → Y} :
    Continuous g ↔ (∀ n : car N, Continuous fun m : car M => g (sm m n)) ∧
        ∀ m : car M, Continuous fun n : car N => g (sm m n) := by
  exact continuous_sup_dom.trans (and_congr
    (continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom))
    (continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom)))

/-- The slice `m ↦ m ∧ n` is continuous. -/
theorem continuous_sm_left {M N : Space} (n : car N) :
    Continuous fun m : car M => (sm m n : SmPt M N) :=
  (continuous_smPt_iff.1 continuous_id).1 n

/-- The slice `n ↦ m ∧ n` is continuous. -/
theorem continuous_sm_right {M N : Space} (m : car M) :
    Continuous fun n : car N => (sm m n : SmPt M N) :=
  (continuous_smPt_iff.1 continuous_id).2 m

/-- The smash product `M ∧ N` with the topology of separate continuity. -/
abbrev smObj (M N : Space) : Space := spc (SmPt M N) (sm (pt M) (pt N))

/-- The map out of `M ∧ N` of a separately continuous function of two variables that is the base
point as soon as one of them is. -/
def smDescHom {M N P : Space} (g : car M → car N → car P) (h₁ : ∀ n, g (pt M) n = pt P)
    (h₂ : ∀ m, g m (pt N) = pt P) (c₁ : ∀ n, Continuous fun m => g m n)
    (c₂ : ∀ m, Continuous (g m)) : smObj M N ⟶ P :=
  homMk (smDesc g (fun n => (h₁ n).trans (h₁ _).symm) fun m => (h₂ m).trans (h₁ _).symm)
    (continuous_smPt_iff.2 ⟨c₁, c₂⟩) (h₁ _)

/-- The value of `smDescHom g` at `m ∧ n` is `g m n`. -/
@[simp] theorem fn_smDescHom {M N P : Space} (g : car M → car N → car P) (h₁) (h₂) (c₁) (c₂)
    (m : car M) (n : car N) : fn (smDescHom (P := P) g h₁ h₂ c₁ c₂) (sm m n) = g m n := rfl

/-- Maps out of `M ∧ N` agree once they agree at all `m ∧ n`. -/
theorem hom_ext_sm {M N P : Space} {f g : smObj M N ⟶ P}
    (h : ∀ m n, fn f (sm m n) = fn g (sm m n)) : f = g :=
  hom_ext (SmPt.ind h)

/-- `f ∧ g`. -/
def smMap {M M' N N' : Space} (f : M ⟶ M') (g : N ⟶ N') : smObj M N ⟶ smObj M' N' :=
  smDescHom (fun m n => sm (fn f m) (fn g n))
    (fun n => by rw [fn_base]; exact sm_pt_left _) (fun m => by rw [fn_base]; exact sm_pt_right _)
    (fun n => (continuous_sm_left (fn g n)).comp (continuous_fn f))
    fun m => (continuous_sm_right (fn f m)).comp (continuous_fn g)

/-- `(f ∧ g)(m ∧ n) = f(m) ∧ g(n)`. -/
@[simp] theorem fn_smMap {M M' N N' : Space} (f : M ⟶ M') (g : N ⟶ N') (m : car M) (n : car N) :
    fn (smMap f g) (sm m n) = sm (fn f m) (fn g n) := rfl

/-- The smash product functor. -/
def smash : Space ⥤ Space ⥤ Space where
  obj M :=
    { obj := smObj M
      map := fun g => smMap (𝟙 M) g
      map_id := fun _ => hom_ext_sm fun _ _ => rfl
      map_comp := fun _ _ => hom_ext_sm fun _ _ => rfl }
  map f :=
    { app := fun N => smMap f (𝟙 N)
      naturality := fun _ _ _ => hom_ext_sm fun _ _ => rfl }
  map_id _ := NatTrans.ext (funext fun _ => hom_ext_sm fun _ _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => hom_ext_sm fun _ _ => rfl)

/-- `α : (M ∧ N) ∧ P ≅ M ∧ (N ∧ P)`. -/
def assocIso (M N P : Space) : smObj (smObj M N) P ≅ smObj M (smObj N P) where
  hom := smDescHom
    (fun x p => smDesc (fun m n => sm m (sm n p))
      (fun n => (sm_pt_left _).trans (sm_pt_left _).symm)
      (fun m => by rw [sm_pt_left]; exact (sm_pt_right _).trans (sm_pt_left _).symm) x)
    (fun p => sm_pt_left _)
    (SmPt.ind fun m n => by
      show sm (N := smObj N P) m (sm n (pt P)) = _
      rw [sm_pt_right]
      exact sm_pt_right _)
    (fun p => continuous_smPt_iff.2 ⟨fun n => continuous_sm_left (N := smObj N P) (sm n p),
      fun m => (continuous_sm_right m).comp (continuous_sm_left p)⟩)
    (SmPt.ind fun m n => (continuous_sm_right m).comp (continuous_sm_right n))
  inv := smDescHom
    (fun m y => smDesc (fun n p => sm (sm m n) p)
      (fun p => by rw [sm_pt_right]; exact (sm_pt_left _).trans (sm_pt_left _).symm)
      (fun n => (sm_pt_right _).trans (sm_pt_right _).symm) y)
    (SmPt.ind fun n p => by
      show sm (M := smObj M N) (sm (pt M) n) p = _
      rw [sm_pt_left]
      exact sm_pt_left _)
    (fun m => sm_pt_right _)
    (SmPt.ind fun n p => (continuous_sm_left p).comp (continuous_sm_left n))
    (fun m => continuous_smPt_iff.2 ⟨fun p => (continuous_sm_left p).comp (continuous_sm_right m),
      fun n => continuous_sm_right (M := smObj M N) (sm m n)⟩)
  hom_inv_id := hom_ext_sm (SmPt.ind fun _ _ _ => rfl)
  inv_hom_id := hom_ext_sm fun m => SmPt.ind fun _ _ => rfl

/-- `τ : M ∧ N ≅ N ∧ M`. -/
def braidIso (M N : Space) : smObj M N ≅ smObj N M where
  hom := smDescHom (fun m n => sm n m) (fun _ => sm_pt_right _) (fun _ => sm_pt_left _)
    (fun n => continuous_sm_right n) fun m => continuous_sm_left m
  inv := smDescHom (fun n m => sm m n) (fun _ => sm_pt_right _) (fun _ => sm_pt_left _)
    (fun m => continuous_sm_right m) fun n => continuous_sm_left n
  hom_inv_id := hom_ext_sm fun _ _ => rfl
  inv_hom_id := hom_ext_sm fun _ _ => rfl

/-- The sphere `S⁰`: two points, the base point being `false`. -/
abbrev sphere : Space := spc Bool false

/-- `λ : S ∧ M → M`, `(1, m) ↦ m`. -/
def unitMapApp (M : Space) : smObj sphere M ⟶ M :=
  smDescHom (fun s m => cond s m (pt M)) (fun _ => rfl) (fun s => by cases s <;> rfl)
    (fun _ => continuous_of_discreteTopology)
    fun s => by cases s; exacts [continuous_const, continuous_id]

/-- `λ⁻¹ : M → S ∧ M`, `m ↦ (1, m)`. -/
def unitMapInv (M : Space) : M ⟶ smObj sphere M :=
  homMk (fun m => sm (M := sphere) true m) (continuous_sm_right (M := sphere) true)
    (sm_pt_right (M := sphere) true)

/-- `λ` is invertible: every based space is an S-module. -/
instance isIso_unitMapApp (M : Space) : IsIso (unitMapApp M) :=
  ⟨⟨unitMapInv M, hom_ext_sm fun s m => by
      cases s
      · exact (sm_pt_right (M := sphere) true).trans (sm_pt_left (M := sphere) m).symm
      · rfl,
    hom_ext fun _ => rfl⟩⟩

/-- `λ` as a natural transformation. -/
def unitMap : smash.obj sphere ⟶ 𝟭 Space where
  app := unitMapApp
  naturality _ _ f := hom_ext_sm fun s m => by
    cases s
    · exact (fn_base f).symm
    · rfl

/-- The based continuous functions `N → P`, with the topology of pointwise convergence. -/
abbrev FnPt (N P : Space) : Type := {φ : car N → car P // Continuous φ ∧ φ (pt N) = pt P}

/-- A map into the function space is continuous when its values at all points are. -/
theorem continuous_fnPt_iff {N P : Space} {Y : Type} [TopologicalSpace Y] {g : Y → FnPt N P} :
    Continuous g ↔ ∀ n, Continuous fun y => (g y).1 n :=
  continuous_induced_rng.trans continuous_pi_iff

/-- Evaluation at a point is continuous on the function space. -/
theorem continuous_eval {N P : Space} (n : car N) : Continuous fun φ : FnPt N P => φ.1 n :=
  continuous_fnPt_iff.1 continuous_id n

/-- `F(N, P)`, with pointwise convergence. -/
abbrev fnObj (N P : Space) : Space := spc (FnPt N P) ⟨fun _ => pt P, continuous_const, rfl⟩

/-- `F(f, g) : F(N, P) → F(N', P')`, `φ ↦ g ∘ φ ∘ f`. -/
def fnMap {N N' P P' : Space} (f : N' ⟶ N) (g : P ⟶ P') : fnObj N P ⟶ fnObj N' P' :=
  homMk (N := fnObj N' P') (fun φ : FnPt N P => ⟨fun n => fn g (φ.1 (fn f n)),
      (continuous_fn g).comp (φ.2.1.comp (continuous_fn f)), by
      simp only [fn_base, φ.2.2]⟩)
    (continuous_fnPt_iff.2 fun n => (continuous_fn g).comp (continuous_eval _))
    (Subtype.ext (funext fun _ => fn_base g))

/-- The function-object functor `F`. -/
def function : Spaceᵒᵖ ⥤ Space ⥤ Space where
  obj N :=
    { obj := fnObj N.unop
      map := fun g => fnMap (𝟙 _) g
      map_id := fun _ => hom_ext fun _ => rfl
      map_comp := fun _ _ => hom_ext fun _ => rfl }
  map f :=
    { app := fun P => fnMap f.unop (𝟙 P)
      naturality := fun _ _ _ => hom_ext fun _ => rfl }
  map_id _ := NatTrans.ext (funext fun _ => hom_ext fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => hom_ext fun _ => rfl)

/-- The unit `M → F(N, M ∧ N)`, `m ↦ (n ↦ m ∧ n)`. -/
def adjUnitApp (N M : Space) : M ⟶ fnObj N (smObj M N) :=
  homMk (N := fnObj N (smObj M N))
    (fun m => ⟨fun n => sm m n, continuous_sm_right m, sm_pt_right m⟩)
    (continuous_fnPt_iff.2 fun n => continuous_sm_left n)
    (Subtype.ext (funext fun n => sm_pt_left n))

/-- The counit `F(N, P) ∧ N → P`, `(φ, n) ↦ φ(n)`. -/
def adjCounitApp (N P : Space) : smObj (fnObj N P) N ⟶ P :=
  smDescHom (M := fnObj N P) (fun (φ : FnPt N P) n => φ.1 n) (fun _ => rfl) (fun φ => φ.2.2)
    (fun n => continuous_eval n) fun φ => φ.2.1

/-- `(− ∧ N) ⊣ F(N, −)`. -/
def adj (N : Space) : smash.flip.obj N ⊣ function.obj (op N) where
  unit :=
    { app := adjUnitApp N
      naturality := fun _ _ _ => hom_ext fun _ => rfl }
  counit :=
    { app := adjCounitApp N
      naturality := fun _ _ _ => hom_ext_sm fun _ _ => rfl }
  left_triangle_components _ := hom_ext_sm fun _ _ => rfl
  right_triangle_components _ := hom_ext fun _ => rfl

/-- `F(f, 1)` is the conjugate of `− ∧ f` under the adjunctions. -/
theorem conjugate_flip_map {N N' : Space} (f : N ⟶ N') :
    conjugateEquiv (adj N') (adj N) (smash.flip.map f) = function.map f.op := by
  refine NatTrans.ext (funext fun P => ?_)
  rw [conjugateEquiv_apply_app]
  exact hom_ext fun _ => rfl

end ComplementaryLemmas.SeparateSmash
