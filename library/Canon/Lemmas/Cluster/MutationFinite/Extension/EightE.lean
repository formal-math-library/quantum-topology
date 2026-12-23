import Canon.Lemmas.Cluster.MutationFinite.ExtensionCheck

/-!
# The extensions of the representative of type `E₈` by one vertex

A certificate that every nonzero extension of the representative with entries at most two in
absolute value reaches affine `E₈` or has an unbounded class.
-/

namespace Cluster.Quiv

/-- The part of the certificate for the new rows that begin with `[-1, 0, 0, -1]`. -/
def extTreeEightEPart1 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1] 2 0)
    (.big [2, 3, 4, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [3, 4, 5, 8] [1, 2] 3 0)
      (.big [2, 3, 4, 5, 8] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [2, 3, 7, 8] [1, 2] 3 0)
          (.big [0, 1, 2, 3, 7, 8] [1, 2, 3, 4] 5 0)
          (.big [0, 1, 2, 3, 4, 7, 8] [3, 2, 4, 5, 1, 6] 2 0)
          (.big [0, 1, 2, 3, 7, 8] [1, 2, 3, 5] 4 0)
          (.big [2, 3, 7, 8] [1, 3] 2 0))
        (.branch
          (.big [2, 3, 7, 8] [1, 2] 3 0)
          (.big [0, 1, 2, 3, 7, 8] [1, 2, 3, 4] 5 0)
          (.big [0, 1, 2, 3, 4, 8] [1, 3, 4, 2, 5, 0] 5 3)
          (.big [0, 1, 2, 3, 7, 8] [1, 2, 3, 5] 4 0)
          (.big [2, 3, 7, 8] [1, 3] 2 0))
        (.branch
          (.big [2, 3, 7, 8] [1, 2] 3 0)
          (.big [0, 1, 2, 3, 7, 8] [1, 2, 3, 4] 5 0)
          (.big [0, 1, 2, 3, 6, 8] [1, 2, 3, 5, 0] 5 4)
          (.big [0, 1, 2, 3, 7, 8] [1, 2, 3, 5] 4 0)
          (.big [2, 3, 7, 8] [1, 3] 2 0))
        (.big [3, 6, 8] [2, 1] 2 0))
      (.big [2, 3, 4, 5, 8] [2, 4, 1, 3] 1 0)
      (.big [3, 4, 5, 8] [1, 3] 2 0))
    (.big [2, 3, 4, 8] [3, 1, 2] 1 0)
    (.big [3, 4, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[-1, 0, 0, -1]` is correct. -/
theorem check_extTreeEightEPart1 :
    extTreeEightEPart1.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [-1, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[-1, 0, 0, 0]`. -/
def extTreeEightEPart2 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1, 2] 1 0)
    (.branch
      (.big [4, 5, 8] [1] 2 0)
      (.big [3, 4, 5, 8] [2, 1, 3] 1 0)
      (.branch
        (.big [4, 5, 6, 8] [1, 2] 3 0)
        (.big [3, 4, 5, 6, 8] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 7, 8] [1, 2, 3, 4, 5] 6 0)
          (.big [0, 1, 2, 3, 4, 5, 8] [4, 2, 3, 1, 6, 5, 0] 6 1)
          (.big [0, 1, 2, 3, 4, 7, 8] [1, 2, 3, 4, 6] 5 0)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.big [3, 4, 5, 6, 8] [2, 4, 1, 3] 1 0)
        (.big [4, 5, 6, 8] [1, 3] 2 0))
      (.big [3, 4, 5, 8] [3, 1, 2] 1 0)
      (.big [4, 5, 8] [2] 1 0))
    (.branch
      (.big [4, 5, 8] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [4, 5, 6, 8] [2, 1, 3] 1 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 5, 7, 8] [2, 3, 4, 1, 5, 0] 5 3)
          (.big [0, 1, 2, 3, 4, 5, 7, 8] [5, 4, 2, 3, 1, 7, 0, 7] 6 0)
          (.big [0, 1, 2, 5, 7, 8] [2, 5, 3, 1, 4, 0] 4 3)
          (.big [5, 7, 8] [2, 1] 2 0))
        (.big [4, 5, 6, 8] [3, 1, 2] 1 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 6, 7, 8] [2, 4, 1, 3, 5, 0] 5 3)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 4, 6, 5, 3, 1, 8, 0, 6, 8] 7 0)
          (.big [0, 1, 2, 3, 7, 8] [2, 3, 1, 5, 4, 0] 4 2)
          (.big [6, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 7, 8] [2, 4, 1, 3, 5, 0] 5 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 2, 5, 4, 8, 1, 0, 5, 4, 5, 7, 6, 5, 1, 8, 3, 5, 0] 5 1)
          (.big [0, 1, 2, 3, 7, 8] [2, 3, 1, 5, 4, 0] 4 2)
          (.big [0, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 6, 7, 8] [1, 2, 4, 5, 0] 5 3)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 5, 8, 4, 3, 1, 6, 0, 6] 7 0)
          (.big [0, 1, 2, 3, 7, 8] [2, 3, 1, 5, 4, 0] 4 2)
          (.big [0, 7, 8] [2, 1] 2 0))
        (.big [0, 6, 8] [2, 1] 2 0))
      (.branch
        (.big [0, 6, 8] [0, 2, 1] 2 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 5, 7, 8] [1, 2, 4, 5, 0] 5 3)
          (.big [0, 1, 2, 3, 4, 5, 7, 8] [2, 4, 7, 3, 1, 5, 0, 5] 6 0)
          (.big [0, 1, 2, 3, 7, 8] [2, 5, 3, 1, 4, 0] 4 2)
          (.big [6, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 5, 7, 8] [1, 2, 4, 5, 0] 5 3)
          (.big [0, 1, 2, 3, 4, 5, 6, 8] [5, 2, 4, 3, 7, 1, 5, 0, 6] 7 0)
          (.big [0, 1, 2, 5, 7, 8] [2, 5, 1, 3, 4, 0] 5 4)
          (.big [0, 7, 8] [2, 1] 2 0))
        (.big [0, 5, 6, 8] [1, 3, 2] 3 0)
        (.big [5, 6, 8] [0] 2 1))
      (.big [0, 5, 8] [2, 1] 2 0))
    (.branch
      (.big [0, 5, 8] [0, 2, 1] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [0, 5, 6, 8] [0, 2, 3, 1] 3 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 7, 8] [1, 2, 3, 5, 6] 4 0)
          (.big [0, 1, 2, 3, 4, 7, 8] [2, 3, 6, 1, 4, 0, 4] 5 0)
          (.big [0, 1, 2, 3, 4, 7, 8] [6, 3, 2, 5, 4, 1] 6 0)
          (.big [5, 7, 8] [2, 1] 2 0))
        (.big [0, 5, 6, 8] [1, 2, 3, 1] 3 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 7, 8] [1, 2, 3, 5, 6] 4 0)
          (.big [0, 1, 2, 3, 4, 5, 8] [2, 6, 3, 1, 4, 0] 5 4)
          (.big [0, 1, 2, 4, 7, 8] [5, 1, 2, 4, 3, 0] 5 4)
          (.big [6, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 7, 8] [1, 2, 3, 5, 6] 4 0)
          (.big [0, 1, 2, 3, 4, 5, 8] [2, 3, 1, 6, 4, 0] 5 4)
          (.big [0, 1, 2, 4, 7, 8] [5, 2, 3, 1, 0, 4] 3 0)
          (.big [0, 7, 8] [2, 1] 2 0))
        (.big [0, 4, 5, 6, 8] [1, 2, 4, 3] 4 0)
        (.big [4, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 4, 5, 8] [1, 3, 2] 3 0)
      (.big [4, 5, 8] [0] 2 1))
    (.big [0, 4, 8] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[-1, 0, 0, 0]` is correct. -/
theorem check_extTreeEightEPart2 :
    extTreeEightEPart2.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [-1, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[-1, 0, 0, 1]`. -/
def extTreeEightEPart3 : ExtTree :=
  .branch
    (.big [0, 4, 8] [0, 2, 1] 2 0)
    (.branch
      (.big [4, 5, 8] [1] 2 0)
      (.big [0, 4, 5, 8] [0, 2, 3, 1] 3 0)
      (.branch
        (.big [4, 5, 6, 8] [1, 2] 3 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 7, 8] [1, 2, 4, 5] 3 0)
          (.big [0, 4, 5, 6, 8] [0, 2, 3, 4, 1] 4 0)
          (.big [4, 5, 6, 7, 8] [1, 2, 4, 0] 4 3)
          (.big [6, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 7, 8] [1, 2, 4, 5] 3 0)
          (.big [0, 1, 2, 3, 5, 7, 8] [2, 4, 1, 6, 3, 0, 1, 5] 3 2)
          (.big [0, 1, 2, 3, 7, 8] [1, 2, 0, 3, 4] 5 0)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 7, 8] [1, 2, 4, 5] 3 0)
          (.big [0, 2, 4, 5, 6, 8] [5, 1, 3, 0, 4, 2] 4 0)
          (.big [0, 1, 2, 3, 7, 8] [1, 2, 0, 3, 4] 5 0)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.big [4, 5, 6, 8] [1, 3] 2 0))
      (.big [0, 4, 5, 8] [1, 2, 3, 1] 3 0)
      (.big [4, 5, 8] [2] 1 0))
    (.big [0, 1, 2, 3, 4, 8] [1, 2, 5, 3, 0] 4 3)
    (.big [0, 3, 4, 8] [1, 3, 2] 3 0)
    (.big [3, 4, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[-1, 0, 0, 1]` is correct. -/
theorem check_extTreeEightEPart3 :
    extTreeEightEPart3.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [-1, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[-1, 0, 0]`. -/
def extTreeEightEPart4 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1, 2] 1 0)
    extTreeEightEPart1
    extTreeEightEPart2
    extTreeEightEPart3
    (.big [0, 3, 8] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[-1, 0, 0]` is correct. -/
theorem check_extTreeEightEPart4 :
    extTreeEightEPart4.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [-1, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEPart1
    check_extTreeEightEPart2
    check_extTreeEightEPart3
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[-1, 0, 1]`. -/
def extTreeEightEPart5 : ExtTree :=
  .branch
    (.big [0, 3, 8] [0, 2, 1] 2 0)
    (.branch
      (.big [3, 4, 8] [1] 2 0)
      (.big [0, 3, 4, 8] [0, 2, 3, 1] 3 0)
      (.branch
        (.big [3, 4, 5, 8] [1, 2] 3 0)
        (.big [0, 3, 4, 5, 8] [0, 2, 3, 4, 1] 4 0)
        (.branch
          (.big [5, 6, 8] [1, 2] 1 0)
          (.branch
            (.big [0, 7, 8] [0, 2, 1] 2 0)
            (.big [0, 1, 2, 6, 8] [1, 0, 2, 4, 0] 4 3)
            (.big [0, 1, 2, 7, 8] [1, 4, 2, 0] 3 2)
            (.big [0, 1, 2, 7, 8] [1, 2, 4] 3 0)
            (.big [2, 7, 8] [0] 2 1))
          (.branch
            (.big [0, 7, 8] [0, 2, 1] 2 0)
            (.big [0, 1, 2, 3, 4, 5, 7, 8] [1, 4, 6, 2, 3, 7, 0, 7] 5 0)
            (.big [0, 1, 2, 7, 8] [1, 4, 2, 0] 3 2)
            (.big [0, 1, 2, 7, 8] [1, 2, 4] 3 0)
            (.big [2, 7, 8] [0] 2 1))
          (.branch
            (.big [6, 7, 8] [2, 1] 2 0)
            (.big [0, 1, 2, 6, 8] [1, 2, 0, 4, 2] 4 3)
            (.big [0, 1, 2, 7, 8] [1, 4, 2, 0] 3 2)
            (.big [0, 1, 2, 7, 8] [1, 2, 4] 3 0)
            (.big [2, 7, 8] [0] 2 1))
          (.big [3, 6, 8] [2, 1] 2 0))
        (.big [0, 1, 2, 5, 8] [1, 2, 0, 4, 2] 4 3)
        (.big [3, 4, 5, 8] [1, 3] 2 0))
      (.big [0, 3, 4, 8] [1, 2, 3, 1] 3 0)
      (.big [3, 4, 8] [2] 1 0))
    (.big [0, 1, 2, 3, 8] [1, 4, 2, 0] 3 2)
    (.big [0, 1, 2, 3, 8] [1, 2, 4] 3 0)
    (.big [2, 3, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[-1, 0, 1]` is correct. -/
theorem check_extTreeEightEPart5 :
    extTreeEightEPart5.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [-1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[-1, 0]`. -/
def extTreeEightEPart6 : ExtTree :=
  .branch
    (.big [0, 1, 2, 8] [1, 2] 3 0)
    (.branch
      (.big [2, 3, 8] [1] 2 0)
      (.big [0, 1, 2, 3, 8] [1, 2, 3] 4 0)
      (.big [0, 1, 2, 3, 8] [1, 2, 3, 0, 4] 3 0)
      (.big [0, 1, 2, 3, 8] [1, 2, 4] 3 0)
      (.big [2, 3, 8] [2] 1 0))
    extTreeEightEPart4
    extTreeEightEPart5
    (.big [0, 1, 2, 8] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[-1, 0]` is correct. -/
theorem check_extTreeEightEPart6 :
    extTreeEightEPart6.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [-1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeEightEPart4
    check_extTreeEightEPart5
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[-1, 1]`. -/
def extTreeEightEPart7 : ExtTree :=
  .branch
    (.big [0, 1, 2, 8] [0, 3, 1] 2 0)
    (.branch
      (.big [2, 3, 8] [1] 2 0)
      (.big [0, 1, 3, 8] [0, 1, 3, 0] 3 2)
      (.branch
        (.big [2, 3, 4, 8] [1, 2] 3 0)
        (.big [0, 1, 4, 8] [0, 1, 3, 0] 3 2)
        (.branch
          (.big [4, 5, 8] [1, 2] 1 0)
          (.big [0, 1, 5, 8] [0, 1, 3, 0] 3 2)
          (.branch
            (.big [5, 6, 8] [1, 2] 1 0)
            (.big [0, 1, 6, 8] [0, 1, 3, 0] 3 2)
            (.branch
              (.big [2, 7, 8] [1] 2 0)
              (.big [0, 1, 7, 8] [0, 1, 3, 0] 3 2)
              (.big [0, 1, 2, 3, 4, 5, 7, 8] [2, 6, 4, 1, 3, 7, 2, 0, 2] 5 0)
              (.big [0, 1, 7, 8] [1, 0, 3, 1] 3 2)
              (.big [2, 7, 8] [2] 1 0))
            (.big [0, 1, 6, 8] [1, 0, 3, 1] 3 2)
            (.big [2, 6, 8] [2, 1] 2 0))
          (.big [0, 1, 5, 8] [1, 0, 3, 1] 3 2)
          (.big [2, 5, 8] [2, 1] 2 0))
        (.big [0, 1, 4, 8] [1, 0, 3, 1] 3 2)
        (.big [2, 3, 4, 8] [1, 3] 2 0))
      (.big [0, 1, 3, 8] [1, 0, 3, 1] 3 2)
      (.big [2, 3, 8] [2] 1 0))
    (.big [0, 1, 2, 8] [3, 1, 0] 2 1)
    (.big [0, 1, 2, 8] [1, 3] 2 0)
    (.big [1, 2, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[-1, 1]` is correct. -/
theorem check_extTreeEightEPart7 :
    extTreeEightEPart7.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [-1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[-1]`. -/
def extTreeEightEPart8 : ExtTree :=
  .branch
    (.big [0, 1, 8] [1] 2 0)
    (.branch
      (.big [1, 2, 8] [1] 2 0)
      (.big [0, 1, 2, 8] [1, 2] 3 0)
      (.big [0, 1, 2, 8] [1, 2, 0, 3] 2 0)
      (.big [0, 1, 2, 8] [1, 3] 2 0)
      (.big [1, 2, 8] [2] 1 0))
    extTreeEightEPart6
    extTreeEightEPart7
    (.big [0, 1, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[-1]` is correct. -/
theorem check_extTreeEightEPart8 :
    extTreeEightEPart8.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [-1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeEightEPart6
    check_extTreeEightEPart7
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, -1]`. -/
def extTreeEightEPart9 : ExtTree :=
  .branch
    (.big [1, 2, 8] [1] 2 0)
    (.big [0, 1, 2, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [1, 2, 3, 8] [1, 2] 3 0)
      (.big [0, 1, 2, 3, 8] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [3, 4, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 8] [2, 3, 4, 1, 5] 1 0)
        (.branch
          (.big [4, 5, 8] [1, 2] 1 0)
          (.branch
            (.big [5, 6, 8] [1] 2 0)
            (.big [4, 5, 6, 8] [2, 1, 3] 1 0)
            (.branch
              (.big [1, 2, 7, 8] [1, 2] 3 0)
              (.big [0, 1, 2, 7, 8] [2, 3, 1, 4] 1 0)
              (.big [0, 1, 2, 3, 4, 5, 8] [2, 5, 1, 4, 6, 3, 1] 3 0)
              (.big [0, 1, 2, 7, 8] [2, 4, 1, 3] 1 0)
              (.big [1, 2, 7, 8] [1, 3] 2 0))
            (.big [4, 5, 6, 8] [3, 1, 2] 1 0)
            (.big [5, 6, 8] [2] 1 0))
          (.branch
            (.big [5, 6, 8] [1, 2] 1 0)
            (.branch
              (.big [1, 2, 7, 8] [1, 2] 3 0)
              (.big [0, 1, 2, 7, 8] [2, 3, 1, 4] 1 0)
              (.big [0, 1, 2, 3, 4, 5, 6, 8] [2, 1, 6, 4, 5, 3, 7, 0] 7 1)
              (.big [0, 1, 2, 7, 8] [2, 4, 1, 3] 1 0)
              (.big [1, 2, 7, 8] [1, 3] 2 0))
            (.branch
              (.big [1, 2, 7, 8] [1, 2] 3 0)
              (.big [0, 1, 2, 7, 8] [2, 3, 1, 4] 1 0)
              (.big [0, 1, 2, 3, 4, 5, 7, 8] [2, 1, 6, 3, 5, 7, 4, 0, 1] 4 0)
              (.big [0, 1, 2, 7, 8] [2, 4, 1, 3] 1 0)
              (.big [1, 2, 7, 8] [1, 3] 2 0))
            (.branch
              (.big [1, 2, 7, 8] [1, 2] 3 0)
              (.big [0, 1, 2, 7, 8] [2, 3, 1, 4] 1 0)
              (.big [0, 1, 2, 3, 4, 5, 6, 8] [7, 2, 5, 1, 6, 4, 3, 1] 3 0)
              (.big [0, 1, 2, 7, 8] [2, 4, 1, 3] 1 0)
              (.big [1, 2, 7, 8] [1, 3] 2 0))
            (.big [1, 6, 8] [2, 1] 2 0))
          (.branch
            (.big [1, 6, 8] [0, 2, 1] 2 0)
            (.branch
              (.big [1, 2, 7, 8] [1, 2] 3 0)
              (.big [0, 1, 2, 7, 8] [2, 3, 1, 4] 1 0)
              (.big [0, 1, 2, 3, 4, 5, 8] [2, 6, 1, 4, 3, 1, 5] 3 0)
              (.big [0, 1, 2, 7, 8] [2, 4, 1, 3] 1 0)
              (.big [1, 2, 7, 8] [1, 3] 2 0))
            (.branch
              (.big [1, 2, 7, 8] [1, 2] 3 0)
              (.big [0, 1, 2, 7, 8] [2, 3, 1, 4] 1 0)
              (.big [0, 1, 2, 3, 4, 5, 8] [2, 6, 3, 1, 5, 4, 0] 5 1)
              (.big [0, 1, 2, 7, 8] [2, 4, 1, 3] 1 0)
              (.big [1, 2, 7, 8] [1, 3] 2 0))
            (.big [1, 5, 6, 8] [1, 3, 2] 3 0)
            (.big [5, 6, 8] [0] 2 1))
          (.big [1, 5, 8] [2, 1] 2 0))
        (.big [0, 1, 2, 3, 4, 8] [2, 3, 5, 1, 4] 1 0)
        (.big [1, 4, 8] [2, 1] 2 0))
      (.big [0, 1, 2, 3, 8] [2, 4, 1, 3] 1 0)
      (.big [1, 2, 3, 8] [1, 3] 2 0))
    (.big [0, 1, 2, 8] [3, 1, 2] 1 0)
    (.big [1, 2, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, -1]` is correct. -/
theorem check_extTreeEightEPart9 :
    extTreeEightEPart9.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]`. -/
def extTreeEightEPart10 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1] 2 0)
    (.big [1, 2, 3, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [2, 3, 4, 8] [1, 2] 3 0)
      (.big [1, 2, 3, 4, 8] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [4, 5, 8] [1, 2] 1 0)
        (.branch
          (.big [5, 6, 8] [1] 2 0)
          (.big [4, 5, 6, 8] [2, 1, 3] 1 0)
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [1, 2, 7, 8] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 8] [2, 5, 3, 4, 1, 6] 1 0)
            (.big [1, 2, 7, 8] [3, 1, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.big [4, 5, 6, 8] [3, 1, 2] 1 0)
          (.big [5, 6, 8] [2] 1 0))
        (.branch
          (.big [5, 6, 8] [1, 2] 1 0)
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [1, 2, 7, 8] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 8] [4, 2, 6, 5, 3, 1, 7] 1 0)
            (.big [1, 2, 7, 8] [3, 1, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [1, 2, 7, 8] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 3, 4, 7, 8] [2, 3, 6, 1, 4, 5, 2] 1 0)
            (.big [1, 2, 7, 8] [3, 1, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [1, 2, 7, 8] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 3, 4, 7, 8] [2, 4, 5, 3, 6, 1, 2] 1 0)
            (.big [1, 2, 7, 8] [3, 1, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.big [2, 6, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 6, 8] [0, 2, 1] 2 0)
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [1, 2, 7, 8] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 4, 5, 8] [5, 1, 3, 4, 0, 2] 4 1)
            (.big [1, 2, 7, 8] [3, 1, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [1, 2, 7, 8] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 3, 7, 8] [2, 5, 3, 4, 1, 2] 1 0)
            (.big [1, 2, 7, 8] [3, 1, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.big [2, 5, 6, 8] [1, 3, 2] 3 0)
          (.big [5, 6, 8] [0] 2 1))
        (.big [2, 5, 8] [2, 1] 2 0))
      (.big [1, 2, 3, 4, 8] [2, 4, 1, 3] 1 0)
      (.big [2, 3, 4, 8] [1, 3] 2 0))
    (.big [1, 2, 3, 8] [3, 1, 2] 1 0)
    (.big [2, 3, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]` is correct. -/
theorem check_extTreeEightEPart10 :
    extTreeEightEPart10.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]`. -/
def extTreeEightEPart11 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1] 2 0)
    (.big [2, 3, 4, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [3, 4, 5, 8] [1, 2] 3 0)
      (.big [2, 3, 4, 5, 8] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [2, 3, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 7, 8] [2, 3, 1, 4] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 8] [2, 1, 4, 5, 6, 0, 3] 6 1)
          (.big [1, 2, 3, 7, 8] [2, 4, 1, 3] 1 0)
          (.big [2, 3, 7, 8] [1, 3] 2 0))
        (.branch
          (.big [2, 3, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 7, 8] [2, 3, 1, 4] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 7, 8] [5, 3, 2, 4, 7, 1, 2, 6, 1] 6 0)
          (.big [1, 2, 3, 7, 8] [2, 4, 1, 3] 1 0)
          (.big [2, 3, 7, 8] [1, 3] 2 0))
        (.branch
          (.big [2, 3, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 7, 8] [2, 3, 1, 4] 1 0)
          (.big [2, 3, 4, 5, 6, 8] [2, 5, 1, 4, 0, 3] 4 1)
          (.big [1, 2, 3, 7, 8] [2, 4, 1, 3] 1 0)
          (.big [2, 3, 7, 8] [1, 3] 2 0))
        (.big [3, 6, 8] [2, 1] 2 0))
      (.big [2, 3, 4, 5, 8] [2, 4, 1, 3] 1 0)
      (.big [3, 4, 5, 8] [1, 3] 2 0))
    (.big [2, 3, 4, 8] [3, 1, 2] 1 0)
    (.big [3, 4, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]` is correct. -/
theorem check_extTreeEightEPart11 :
    extTreeEightEPart11.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1]`. -/
def extTreeEightEPart12 : ExtTree :=
  .branch
    (.big [4, 5, 8] [1] 2 0)
    (.big [3, 4, 5, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [4, 5, 6, 8] [1, 2] 3 0)
      (.big [3, 4, 5, 6, 8] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 7, 8] [2, 4, 3, 5, 1, 6] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [7, 4, 2, 3, 5, 1, 0, 8, 7, 6] 5 0)
        (.big [0, 1, 2, 3, 4, 7, 8] [2, 4, 6, 3, 1, 5] 1 0)
        (.big [4, 7, 8] [2, 1] 2 0))
      (.big [3, 4, 5, 6, 8] [2, 4, 1, 3] 1 0)
      (.big [4, 5, 6, 8] [1, 3] 2 0))
    (.big [3, 4, 5, 8] [3, 1, 2] 1 0)
    (.big [4, 5, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1]` is correct. -/
theorem check_extTreeEightEPart12 :
    extTreeEightEPart12.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0]`. -/
def extTreeEightEPart13 : ExtTree :=
  .branch
    (.big [4, 5, 8] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 8] [1] 2 0)
      (.big [4, 5, 6, 8] [2, 1, 3] 1 0)
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 7, 8] [6, 2, 5, 4, 3, 1, 7] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [5, 2, 4, 6, 5, 3, 1, 7, 6, 8, 3, 2, 0, 6] 8 0)
        (.big [1, 2, 3, 4, 5, 7, 8] [2, 4, 6, 3, 1, 5] 1 0)
        (.big [5, 7, 8] [2, 1] 2 0))
      (.big [4, 5, 6, 8] [3, 1, 2] 1 0)
      (.big [5, 6, 8] [2] 1 0))
    (.branch
      (.big [5, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8] [2, 6, 1, 4, 5, 7, 3, 0] 7 1)
        (.next .affineE₈ [1, 0] [2, 7, 0, 1, 3, 4, 5, 6, 8])
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 4, 8, 6, 5, 3, 1, 7] 1 0)
        (.big [6, 7, 8] [2, 1] 2 0))
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 7, 8] [2, 5, 6, 3, 1, 7, 4, 2, 0, 1, 0] 5 1)
        (.zero)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [4, 7, 2, 5, 1, 7, 8, 3, 2, 0, 5, 7, 6, 3] 7 2)
        (.big [2, 7, 8] [0, 1, 2] 1 0))
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [7, 2, 5, 4, 3, 8, 1, 6] 1 0)
        (.next .affineE₈ [1, 0, 8] [2, 7, 0, 1, 3, 4, 5, 6, 8])
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 5, 7, 1, 3, 8, 4, 7, 6, 7] 6 0)
        (.big [2, 7, 8] [0, 1, 2] 1 0))
      (.big [5, 6, 8] [0, 1, 2] 1 0))
    (.branch
      (.branch
        (.big [6, 7, 8] [0, 2] 1 0)
        (.big [6, 7, 8] [0, 2, 0] 2 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 4, 3, 1, 8, 5, 7, 2, 1, 8, 6, 0, 1] 7 6)
        (.big [6, 7, 8] [2, 0] 2 1)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 7, 8] [2, 7, 4, 6, 3, 1, 5] 1 0)
        (.next .affineE₈ [1, 0, 8] [2, 7, 0, 1, 3, 4, 5, 8, 6])
        (.big [0, 1, 2, 3, 4, 5, 7, 8] [3, 2, 7, 5, 4, 6, 1, 7] 1 0)
        (.big [6, 7, 8] [2, 1] 2 0))
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [5, 2, 8, 4, 3, 7, 1, 6] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [4, 2, 5, 3, 5, 1, 6, 7, 8, 2, 0, 5, 1, 6] 8 5)
        (.big [0, 1, 2, 3, 4, 5, 7, 8] [7, 2, 5, 4, 6, 3, 1, 7] 1 0)
        (.big [2, 7, 8] [0, 1, 2] 1 0))
      (.big [4, 5, 6, 8] [1, 0, 2, 3] 2 0)
      (.big [5, 6, 8] [0] 2 1))
    (.big [4, 5, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0]` is correct. -/
theorem check_extTreeEightEPart13 :
    extTreeEightEPart13.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 0, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1]`. -/
def extTreeEightEPart14 : ExtTree :=
  .branch
    (.branch
      (.big [5, 6, 8] [1] 2 0)
      (.big [5, 6, 8] [1] 2 0)
      (.big [5, 6, 8] [1, 0, 2] 1 0)
      (.big [5, 6, 8] [2] 1 0)
      (.big [5, 6, 8] [2] 1 0))
    (.branch
      (.big [5, 6, 8] [1] 2 0)
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [5, 6, 7, 8] [1, 0, 3, 0] 3 2)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 4, 2, 6, 5, 1, 8, 0, 4, 7, 8] 7 1)
        (.big [5, 6, 7, 8] [1, 3, 0] 3 2)
        (.big [5, 6, 7, 8] [1, 3] 2 0))
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 7, 8] [5, 2, 6, 3, 1, 4] 1 0)
        (.next .affineE₈ [1, 0, 8] [2, 7, 0, 1, 3, 4, 8, 5, 6])
        (.big [1, 2, 3, 4, 7, 8] [2, 1, 3, 5, 4, 0, 1] 5 3)
        (.big [5, 7, 8] [2, 1] 2 0))
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [5, 6, 7, 8] [0, 1, 3, 0] 3 2)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 4, 8, 3, 1, 5, 6, 4, 7, 0, 6, 2, 6] 3 2)
        (.big [5, 6, 7, 8] [1, 0, 3, 1] 3 2)
        (.big [5, 7, 8] [2, 1] 2 0))
      (.big [5, 6, 8] [2] 1 0))
    (.branch
      (.big [5, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [2, 3, 4, 5, 7, 8] [5, 4, 1, 2, 0] 3 2)
        (.big [0, 1, 2, 3, 4, 5, 7, 8] [2, 3, 4, 6, 2, 1, 4, 3, 7, 0, 3, 2, 5] 3 1)
        (.big [2, 3, 4, 6, 7, 8] [1, 2, 0, 5, 3, 4, 2] 4 3)
        (.big [6, 7, 8] [2, 1] 2 0))
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 7, 8] [4, 2, 1, 3, 5, 0] 3 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 4, 3, 5, 1, 2, 8, 7, 6, 4, 0, 5] 6 3)
        (.big [2, 3, 4, 5, 7, 8] [1, 2, 5, 0, 3, 4, 2] 5 4)
        (.big [2, 7, 8] [0, 1, 2] 1 0))
      (.branch
        (.big [2, 7, 8] [1, 2] 1 0)
        (.big [4, 5, 6, 7, 8] [0, 1, 4, 2] 4 3)
        (.big [3, 4, 5, 6, 8] [1, 2, 4, 0, 3] 4 2)
        (.big [4, 5, 6, 7, 8] [3, 0, 1, 4, 2] 4 3)
        (.big [2, 7, 8] [0, 1, 2] 1 0))
      (.big [4, 5, 6, 8] [0, 1] 3 2))
    (.big [3, 4, 5, 8] [1, 0, 2, 3] 2 0)
    (.big [4, 5, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1]` is correct. -/
theorem check_extTreeEightEPart14 :
    extTreeEightEPart14.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]`. -/
def extTreeEightEPart15 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1, 2] 1 0)
    extTreeEightEPart12
    extTreeEightEPart13
    extTreeEightEPart14
    (.big [3, 4, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]` is correct. -/
theorem check_extTreeEightEPart15 :
    extTreeEightEPart15.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEPart12
    check_extTreeEightEPart13
    check_extTreeEightEPart14
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]`. -/
def extTreeEightEPart16 : ExtTree :=
  .branch
    (.branch
      (.big [4, 5, 8] [1] 2 0)
      (.big [4, 5, 8] [1] 2 0)
      (.big [4, 5, 8] [1, 0, 2] 1 0)
      (.big [4, 5, 8] [2] 1 0)
      (.big [4, 5, 8] [2] 1 0))
    (.branch
      (.big [4, 5, 8] [1] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [4, 5, 6, 8] [1, 2] 3 0)
        (.big [4, 5, 6, 8] [1, 2, 0, 3] 2 0)
        (.big [4, 5, 6, 8] [1, 3] 2 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [4, 5, 6, 8] [1, 2] 3 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 7, 8] [3, 4, 1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 6, 3, 8, 1, 4, 7, 5, 1, 2, 0] 7 2)
          (.big [4, 5, 6, 7, 8] [1, 2, 4, 0] 4 3)
          (.big [6, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 7, 8] [3, 4, 1, 2] 1 0)
          (.next .affineE₈ [1, 0, 8] [2, 7, 0, 1, 3, 8, 4, 5, 6])
          (.big [1, 2, 3, 7, 8] [1, 3, 0, 2, 4, 1] 4 3)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 7, 8] [3, 4, 1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 5, 1, 3, 1, 4, 7, 8, 6, 2, 3, 0, 8] 3 0)
          (.big [2, 4, 5, 6, 7, 8] [0, 2, 5, 3, 1, 4] 5 3)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.big [4, 5, 6, 8] [1, 3] 2 0))
      (.branch
        (.big [3, 6, 8] [2, 1] 2 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [4, 5, 7, 8] [0, 1, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 4, 5, 7, 8] [2, 3, 1, 6, 7, 4, 5, 1, 2, 0, 7] 1 0)
          (.big [4, 5, 7, 8] [1, 0, 3, 1] 3 2)
          (.big [6, 7, 8] [2, 1] 2 0))
        (.big [4, 5, 6, 8] [3, 1, 0] 2 1)
        (.big [4, 5, 6, 8] [1, 3] 2 0)
        (.big [5, 6, 8] [0] 2 1))
      (.big [4, 5, 8] [2] 1 0))
    (.branch
      (.big [4, 5, 8] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [4, 5, 6, 8] [2, 1, 3] 1 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 7, 8] [3, 4, 1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 7, 8] [2, 3, 1, 4, 5, 6, 3, 0, 1, 2] 4 3)
          (.big [1, 2, 3, 7, 8] [4, 3, 2, 1, 4] 1 0)
          (.big [5, 7, 8] [2, 1] 2 0))
        (.big [4, 5, 6, 8] [3, 1, 2] 1 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 7, 8] [3, 4, 1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 7, 8] [2, 1, 6, 0, 5, 3, 0, 2, 0] 4 2)
          (.big [1, 2, 3, 7, 8] [4, 2, 3, 1, 4] 1 0)
          (.big [6, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 7, 8] [3, 4, 1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 7, 8] [3, 7, 2, 1, 4, 5, 6, 0, 3] 5 1)
          (.big [1, 2, 3, 4, 7, 8] [2, 1, 5, 0, 3, 4] 2 0)
          (.big [2, 3, 7, 8] [0, 1, 2] 3 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 7, 8] [3, 4, 1, 2] 1 0)
          (.big [2, 3, 4, 5, 6, 8] [1, 0, 2, 3, 5, 4] 5 1)
          (.big [2, 3, 4, 7, 8] [3, 0, 4, 1, 3] 2 1)
          (.big [2, 3, 7, 8] [0, 1, 2] 3 0))
        (.big [3, 4, 5, 6, 8] [0, 1, 2] 4 3))
      (.branch
        (.big [3, 6, 8] [2, 1] 2 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [2, 3, 4, 5, 7, 8] [1, 2, 4, 5] 3 0)
          (.big [2, 3, 4, 5, 8] [1, 2, 0, 3, 4] 3 0)
          (.big [2, 3, 4, 5, 8] [1, 0, 2, 4, 3] 4 1)
          (.big [6, 7, 8] [2, 1] 2 0))
        (.big [3, 4, 5, 6, 8] [0, 1, 2, 4] 3 2)
        (.big [3, 4, 5, 6, 8] [0, 1, 2] 4 3)
        (.big [5, 6, 8] [0] 2 1))
      (.big [3, 4, 5, 8] [0, 1] 3 2))
    (.big [2, 3, 4, 8] [1, 0, 2, 3] 2 0)
    (.big [3, 4, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]` is correct. -/
theorem check_extTreeEightEPart16 :
    extTreeEightEPart16.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]`. -/
def extTreeEightEPart17 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1, 2] 1 0)
    extTreeEightEPart11
    extTreeEightEPart15
    extTreeEightEPart16
    (.big [2, 3, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]` is correct. -/
theorem check_extTreeEightEPart17 :
    extTreeEightEPart17.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEPart11
    check_extTreeEightEPart15
    check_extTreeEightEPart16
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -1]`. -/
def extTreeEightEPart18 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1] 2 0)
    (.branch
      (.big [4, 5, 8] [1] 2 0)
      (.big [3, 4, 5, 8] [1, 2] 3 0)
      (.big [3, 4, 5, 8] [1, 2, 0, 3] 2 0)
      (.big [3, 4, 5, 8] [1, 3] 2 0)
      (.big [4, 5, 8] [2] 1 0))
    (.branch
      (.big [3, 4, 5, 8] [1, 2] 3 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [3, 4, 5, 6, 8] [1, 2, 3] 4 0)
        (.branch
          (.big [2, 3, 7, 8] [1, 2, 3] 2 0)
          (.big [3, 4, 5, 6, 8] [2, 4, 0, 1, 4] 3 1)
          (.big [3, 4, 5, 6, 7, 8] [2, 3, 4, 1, 5, 0] 5 2)
          (.big [2, 5, 7, 8] [0, 3, 2] 3 1)
          (.big [2, 7, 8] [0] 2 1))
        (.big [3, 4, 5, 6, 8] [1, 2, 4] 3 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [2, 3, 7, 8] [1, 2, 3] 2 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 8] [4, 0, 5, 3, 6, 2, 7] 2 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 4, 6, 5, 8, 1, 3, 7, 0] 7 1)
          (.big [2, 6, 7, 8] [0, 3, 2] 3 1)
          (.big [2, 7, 8] [0] 2 1))
        (.branch
          (.big [2, 3, 7, 8] [1, 2, 3] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [5, 1, 3, 2, 7, 4, 5, 2, 8, 0, 1, 3, 7, 5, 6, 2, 8, 0] 6 2)
          (.next .affineE₈ [1, 0, 8] [2, 7, 0, 1, 8, 3, 4, 5, 6])
          (.big [1, 2, 7, 8] [1, 0, 2, 3] 2 0)
          (.big [2, 7, 8] [0] 2 1))
        (.branch
          (.big [6, 7, 8] [2, 1] 2 0)
          (.big [2, 3, 4, 5, 6, 7, 8] [3, 2, 1, 6, 4, 5, 1] 6 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [4, 2, 8, 1, 6, 3, 7, 5, 8, 0, 8] 1 0)
          (.big [1, 2, 7, 8] [1, 0, 2, 3] 2 0)
          (.big [2, 7, 8] [0] 2 1))
        (.big [3, 6, 8] [2, 1] 2 0))
      (.branch
        (.big [2, 6, 8] [2, 1] 2 0)
        (.branch
          (.big [5, 7, 8] [2, 1] 2 0)
          (.big [2, 3, 4, 5, 7, 8] [4, 2, 5, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 7, 8] [2, 4, 7, 5, 3, 1, 7, 6, 1] 6 0)
          (.big [2, 6, 7, 8] [0, 3, 2] 3 1)
          (.big [2, 7, 8] [0] 2 1))
        (.big [3, 4, 5, 6, 8] [1, 4, 2, 0] 3 2)
        (.big [3, 4, 5, 6, 8] [1, 2, 4] 3 0)
        (.big [5, 6, 8] [0] 2 1))
      (.big [3, 4, 5, 8] [1, 3] 2 0))
    (.branch
      (.big [2, 5, 8] [2, 1] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [2, 5, 6, 8] [2, 3, 1] 3 0)
        (.branch
          (.big [4, 7, 8] [2, 1] 2 0)
          (.big [3, 4, 7, 8] [0, 1, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 4, 7, 8] [2, 6, 1, 3, 5, 4, 0, 6, 0] 6 2)
          (.big [2, 5, 7, 8] [0, 3, 2] 3 1)
          (.big [2, 7, 8] [0] 2 1))
        (.big [3, 4, 6, 8] [1, 0, 3, 1] 3 2)
        (.big [5, 6, 8] [2] 1 0))
      (.big [3, 4, 5, 8] [3, 1, 0] 2 1)
      (.big [3, 4, 5, 8] [1, 3] 2 0)
      (.big [4, 5, 8] [0] 2 1))
    (.big [3, 4, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -1]` is correct. -/
theorem check_extTreeEightEPart18 :
    extTreeEightEPart18.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 0, 1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0]`. -/
def extTreeEightEPart19 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1, 2] 1 0)
    (.branch
      (.big [4, 5, 8] [1] 2 0)
      (.big [3, 4, 5, 8] [2, 1, 3] 1 0)
      (.branch
        (.big [4, 5, 6, 8] [1, 2] 3 0)
        (.big [3, 4, 5, 6, 8] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [4, 7, 8] [0, 2, 1] 2 0)
          (.next .affineE₈ [6, 5, 8, 4, 2, 1, 0] [4, 3, 8, 7, 0, 1, 2, 5, 6])
          (.big [0, 1, 2, 3, 5, 7, 8] [2, 4, 1, 3, 0, 6, 5, 3] 5 1)
          (.big [2, 4, 7, 8] [0, 3, 2] 3 1)
          (.big [2, 7, 8] [0] 2 1))
        (.big [3, 4, 5, 6, 8] [2, 4, 1, 3] 1 0)
        (.big [4, 5, 6, 8] [1, 3] 2 0))
      (.big [3, 4, 5, 8] [3, 1, 2] 1 0)
      (.big [4, 5, 8] [2] 1 0))
    (.branch
      (.big [4, 5, 8] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [4, 5, 6, 8] [2, 1, 3] 1 0)
        (.branch
          (.big [5, 7, 8] [0, 2, 1] 2 0)
          (.next .affineE₈ [5, 8, 7, 5, 6, 4, 2, 1, 0, 7] [4, 8, 7, 3, 0, 1, 2, 6, 5])
          (.big [0, 1, 2, 3, 7, 8] [2, 1, 3, 4, 5, 0, 1] 5 4)
          (.big [2, 5, 7, 8] [0, 3, 2] 3 1)
          (.big [2, 7, 8] [0] 2 1))
        (.big [4, 5, 6, 8] [3, 1, 2] 1 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [0, 2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 7, 8] [2, 3, 1, 4, 0, 7, 3, 5, 6, 4, 7] 6 3)
          (.big [1, 2, 3, 4, 7, 8] [1, 2, 0, 5, 3, 4, 2] 5 4)
          (.big [2, 6, 7, 8] [0, 3, 2] 3 1)
          (.big [2, 7, 8] [0] 2 1))
        (.branch
          (.big [0, 1, 2, 3, 7, 8] [2, 4, 5, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 5, 1, 3, 7, 4, 8, 0, 1, 4, 2, 1] 6 4)
          (.big [0, 1, 2, 3, 4, 7, 8] [2, 3, 1, 6, 3, 5, 4] 3 0)
          (.big [1, 2, 3, 7, 8] [1, 0, 2, 3] 4 0)
          (.big [2, 7, 8] [0] 2 1))
        (.branch
          (.big [6, 7, 8] [2, 1] 2 0)
          (.big [1, 2, 3, 4, 5, 6, 8] [1, 3, 2, 0, 4, 6, 5] 6 2)
          (.big [1, 2, 3, 4, 5, 6, 7, 8] [4, 1, 2, 6, 7, 0, 3] 6 5)
          (.big [1, 2, 3, 7, 8] [1, 0, 2, 3] 4 0)
          (.big [2, 7, 8] [0] 2 1))
        (.big [2, 6, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [2, 6, 8] [2, 1] 2 0)
        (.branch
          (.big [5, 7, 8] [2, 1] 2 0)
          (.big [1, 2, 3, 4, 5, 8] [1, 3, 2, 0, 4, 5] 4 0)
          (.big [1, 2, 3, 4, 5, 7, 8] [1, 5, 2, 6, 0, 3] 5 4)
          (.big [2, 6, 7, 8] [0, 3, 2] 3 1)
          (.big [2, 7, 8] [0] 2 1))
        (.branch
          (.big [5, 7, 8] [2, 1] 2 0)
          (.big [2, 3, 4, 5, 6, 8] [2, 0, 3, 5, 1, 3] 4 1)
          (.big [2, 3, 4, 5, 6, 8] [1, 2, 0, 3, 5] 4 3)
          (.big [1, 2, 3, 7, 8] [1, 0, 2, 3] 4 0)
          (.big [2, 7, 8] [0] 2 1))
        (.big [2, 3, 4, 5, 6, 8] [0, 1, 2, 3] 5 4)
        (.big [5, 6, 8] [0] 2 1))
      (.big [2, 3, 4, 5, 8] [0, 1, 2] 4 3))
    (.big [1, 2, 3, 4, 8] [1, 0, 2, 4, 3] 4 1)
    (.big [2, 3, 4, 8] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0]` is correct. -/
theorem check_extTreeEightEPart19 :
    extTreeEightEPart19.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 0, 1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]`. -/
def extTreeEightEPart20 : ExtTree :=
  .branch
    (.branch
      (.big [3, 4, 8] [1] 2 0)
      (.big [3, 4, 8] [1] 2 0)
      (.big [3, 4, 8] [1, 0, 2] 1 0)
      (.big [3, 4, 8] [2] 1 0)
      (.big [3, 4, 8] [2] 1 0))
    extTreeEightEPart18
    extTreeEightEPart19
    (.big [1, 2, 3, 8] [1, 0, 2, 3] 2 0)
    (.big [2, 3, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]` is correct. -/
theorem check_extTreeEightEPart20 :
    extTreeEightEPart20.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 0, 1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEPart18
    check_extTreeEightEPart19
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0]`. -/
def extTreeEightEPart21 : ExtTree :=
  .branch
    (.big [1, 2, 8] [1, 2] 1 0)
    extTreeEightEPart10
    extTreeEightEPart17
    extTreeEightEPart20
    (.big [1, 2, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0]` is correct. -/
theorem check_extTreeEightEPart21 :
    extTreeEightEPart21.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEPart10
    check_extTreeEightEPart17
    check_extTreeEightEPart20
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 1, -1]`. -/
def extTreeEightEPart22 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1] 2 0)
    (.branch
      (.big [3, 4, 8] [1] 2 0)
      (.big [2, 3, 4, 8] [1, 2] 3 0)
      (.big [2, 3, 4, 8] [1, 2, 0, 3] 2 0)
      (.big [2, 3, 4, 8] [1, 3] 2 0)
      (.big [3, 4, 8] [2] 1 0))
    (.branch
      (.big [2, 3, 4, 8] [1, 2] 3 0)
      (.branch
        (.big [4, 5, 8] [1] 2 0)
        (.big [2, 3, 4, 5, 8] [1, 2, 3] 4 0)
        (.branch
          (.big [4, 5, 6, 8] [1, 2] 3 0)
          (.big [2, 3, 4, 5, 6, 8] [1, 2, 3, 4] 5 0)
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [2, 3, 4, 7, 8] [1, 2, 3] 4 0)
            (.big [2, 3, 4, 7, 8] [1, 3, 2, 0, 4] 3 0)
            (.big [2, 3, 4, 7, 8] [1, 2, 4] 3 0)
            (.big [2, 7, 8] [2] 1 0))
          (.big [2, 3, 4, 5, 6, 8] [1, 2, 3, 5] 4 0)
          (.big [4, 5, 6, 8] [1, 3] 2 0))
        (.big [2, 3, 4, 5, 8] [1, 2, 4] 3 0)
        (.big [4, 5, 8] [2] 1 0))
      (.branch
        (.big [4, 5, 8] [1, 2] 1 0)
        (.branch
          (.big [5, 6, 8] [1] 2 0)
          (.big [4, 5, 6, 8] [2, 1, 3] 1 0)
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [2, 3, 4, 5, 7, 8] [1, 2, 3, 4] 5 0)
            (.big [2, 3, 4, 5, 6, 8] [3, 1, 2, 4, 0, 5] 4 0)
            (.big [2, 5, 7, 8] [0, 2, 3, 0] 3 1)
            (.big [2, 7, 8] [2] 1 0))
          (.big [4, 5, 6, 8] [3, 1, 2] 1 0)
          (.big [5, 6, 8] [2] 1 0))
        (.branch
          (.big [5, 6, 8] [1, 2] 1 0)
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [2, 3, 7, 8] [1, 2, 0, 3] 1 0)
            (.big [1, 2, 3, 4, 5, 6, 7, 8] [6, 1, 3, 5, 2, 0, 4, 7, 6] 7 1)
            (.big [2, 6, 7, 8] [0, 2, 3, 0] 3 1)
            (.big [2, 7, 8] [2] 1 0))
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [2, 3, 7, 8] [1, 2, 0, 3] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 2, 5, 4, 1, 8, 3, 5, 7, 6, 2, 5, 7, 0, 3, 1, 7, 5, 0] 7 3)
            (.big [2, 3, 7, 8] [1, 3, 0, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [2, 6, 7, 8] [2, 3, 0] 3 1)
            (.big [1, 2, 3, 4, 5, 6, 7, 8] [4, 7, 0, 2, 3, 6, 4, 1, 5] 6 1)
            (.big [2, 3, 7, 8] [1, 3, 0, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.big [2, 6, 8] [2, 1] 2 0))
        (.branch
          (.big [1, 6, 8] [2, 1] 2 0)
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [2, 5, 7, 8] [2, 3, 0] 3 1)
            (.big [1, 2, 3, 4, 5, 7, 8] [2, 6, 5, 0, 3, 1, 4] 5 1)
            (.big [2, 6, 7, 8] [0, 2, 3, 0] 3 1)
            (.big [2, 7, 8] [2] 1 0))
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [2, 5, 7, 8] [2, 3, 0] 3 1)
            (.big [2, 3, 4, 5, 6, 8] [5, 3, 1, 0, 4, 2] 3 0)
            (.big [2, 3, 7, 8] [1, 3, 0, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.big [2, 5, 6, 8] [1, 3, 2] 3 0)
          (.big [5, 6, 8] [0] 2 1))
        (.big [2, 5, 8] [2, 1] 2 0))
      (.branch
        (.big [1, 5, 8] [2, 1] 2 0)
        (.branch
          (.big [5, 6, 8] [1] 2 0)
          (.big [1, 5, 6, 8] [2, 3, 1] 3 0)
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [2, 3, 4, 7, 8] [1, 3, 4] 2 0)
            (.big [2, 3, 4, 7, 8] [4, 1, 2, 0, 2] 3 0)
            (.big [2, 5, 7, 8] [0, 2, 3, 0] 3 1)
            (.big [2, 7, 8] [2] 1 0))
          (.big [2, 5, 6, 8] [1, 2, 3, 1] 3 0)
          (.big [5, 6, 8] [2] 1 0))
        (.big [2, 3, 4, 5, 8] [1, 4, 2, 0] 3 2)
        (.big [2, 3, 4, 5, 8] [1, 2, 4] 3 0)
        (.big [4, 5, 8] [0] 2 1))
      (.big [2, 3, 4, 8] [1, 3] 2 0))
    (.branch
      (.big [1, 4, 8] [2, 1] 2 0)
      (.branch
        (.big [4, 5, 8] [1] 2 0)
        (.big [1, 4, 5, 8] [2, 3, 1] 3 0)
        (.branch
          (.big [4, 5, 6, 8] [1, 2] 3 0)
          (.big [2, 3, 6, 8] [0, 1, 3, 0] 3 2)
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [2, 3, 7, 8] [2, 3] 1 0)
            (.big [2, 3, 7, 8] [2, 3, 0, 1] 2 0)
            (.big [2, 3, 7, 8] [0, 1, 2] 3 0)
            (.big [2, 7, 8] [2] 1 0))
          (.big [2, 3, 6, 8] [1, 0, 3, 1] 3 2)
          (.big [4, 5, 6, 8] [1, 3] 2 0))
        (.big [2, 3, 5, 8] [1, 0, 3, 1] 3 2)
        (.big [4, 5, 8] [2] 1 0))
      (.big [2, 3, 4, 8] [3, 1, 0] 2 1)
      (.big [2, 3, 4, 8] [1, 3] 2 0)
      (.big [3, 4, 8] [0] 2 1))
    (.big [2, 3, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, -1]` is correct. -/
theorem check_extTreeEightEPart22 :
    extTreeEightEPart22.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1, 0]`. -/
def extTreeEightEPart23 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1, 2] 1 0)
    (.branch
      (.big [3, 4, 8] [1] 2 0)
      (.big [2, 3, 4, 8] [2, 1, 3] 1 0)
      (.branch
        (.big [3, 4, 5, 8] [1, 2] 3 0)
        (.big [2, 3, 4, 5, 8] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [5, 6, 8] [1, 2] 1 0)
          (.branch
            (.big [2, 3, 7, 8] [1, 2] 3 0)
            (.big [2, 3, 4, 7, 8] [3, 1, 4, 0, 4] 2 0)
            (.big [1, 3, 4, 5, 6, 8] [2, 5, 3, 4, 1, 0] 5 1)
            (.big [1, 2, 6, 7, 8] [0, 1, 4, 3] 4 2)
            (.big [1, 2, 7, 8] [0, 1] 3 2))
          (.branch
            (.big [2, 3, 7, 8] [1, 2] 3 0)
            (.big [2, 3, 4, 7, 8] [1, 3, 4, 0, 2] 4 1)
            (.next .affineE₈ [0, 1, 8, 0, 2, 7] [8, 1, 2, 7, 0, 3, 4, 5, 6])
            (.big [0, 1, 2, 7, 8] [1, 0, 2, 4, 3] 4 1)
            (.big [1, 2, 7, 8] [0, 1] 3 2))
          (.branch
            (.big [2, 3, 7, 8] [1, 2] 3 0)
            (.big [2, 3, 6, 7, 8] [1, 3, 4, 0] 4 2)
            (.big [2, 3, 4, 5, 6, 8] [5, 3, 2, 1, 4] 1 0)
            (.big [0, 1, 2, 7, 8] [1, 0, 2, 4, 3] 4 1)
            (.big [1, 2, 7, 8] [0, 1] 3 2))
          (.big [3, 6, 8] [2, 1] 2 0))
        (.big [2, 3, 4, 5, 8] [2, 4, 1, 3] 1 0)
        (.big [3, 4, 5, 8] [1, 3] 2 0))
      (.big [2, 3, 4, 8] [3, 1, 2] 1 0)
      (.big [3, 4, 8] [2] 1 0))
    (.branch
      (.big [3, 4, 8] [1, 2] 1 0)
      (.branch
        (.big [4, 5, 8] [1] 2 0)
        (.big [3, 4, 5, 8] [2, 1, 3] 1 0)
        (.branch
          (.big [4, 5, 6, 8] [1, 2] 3 0)
          (.big [3, 4, 5, 6, 8] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [2, 7, 8] [1, 2] 1 0)
            (.big [2, 3, 4, 5, 7, 8] [2, 4, 3, 5, 1, 0, 5] 2 1)
            (.next .affineE₈ [0, 3, 4, 5, 6, 2, 7, 8, 6, 2, 4, 3] [6, 8, 2, 5, 3, 4, 7, 1, 0])
            (.big [1, 2, 4, 7, 8] [0, 1, 4, 3] 4 2)
            (.big [1, 2, 7, 8] [0, 1] 3 2))
          (.big [3, 4, 5, 6, 8] [2, 4, 1, 3] 1 0)
          (.big [4, 5, 6, 8] [1, 3] 2 0))
        (.big [3, 4, 5, 8] [3, 1, 2] 1 0)
        (.big [4, 5, 8] [2] 1 0))
      (.branch
        (.big [4, 5, 8] [1, 2] 1 0)
        (.branch
          (.big [5, 6, 8] [1] 2 0)
          (.big [4, 5, 6, 8] [2, 1, 3] 1 0)
          (.branch
            (.big [2, 7, 8] [1, 2] 1 0)
            (.big [2, 3, 4, 5, 6, 7, 8] [3, 5, 4, 6, 1, 2, 0, 3] 6 0)
            (.big [0, 1, 2, 3, 5, 6, 7, 8] [7, 2, 1, 4, 3, 0, 2, 7, 6, 5, 4] 1 0)
            (.big [1, 2, 5, 7, 8] [0, 1, 4, 3] 4 2)
            (.big [1, 2, 7, 8] [0, 1] 3 2))
          (.big [4, 5, 6, 8] [3, 1, 2] 1 0)
          (.big [5, 6, 8] [2] 1 0))
        (.branch
          (.big [5, 6, 8] [1, 2] 1 0)
          (.branch
            (.big [2, 7, 8] [1, 2] 1 0)
            (.next .affineE₈ [1, 0, 2, 3, 8, 0, 4, 5, 6, 2, 7, 8] [6, 8, 0, 3, 7, 2, 4, 5, 1])
            (.big [0, 1, 2, 3, 6, 7, 8] [2, 1, 6, 3, 5, 0, 4, 6] 5 0)
            (.big [1, 2, 6, 7, 8] [0, 1, 4, 3] 4 2)
            (.big [1, 2, 7, 8] [0, 1] 3 2))
          (.branch
            (.big [2, 7, 8] [1, 2] 1 0)
            (.next .affineE₈ [8, 7, 1, 0] [7, 8, 0, 1, 2, 3, 4, 5, 6])
            (.big [0, 1, 2, 3, 4, 5, 7, 8] [1, 2, 5, 3, 7, 6, 4, 0, 7] 3 0)
            (.big [0, 1, 2, 7, 8] [1, 0, 2, 4, 3] 4 1)
            (.big [1, 2, 7, 8] [0, 1] 3 2))
          (.branch
            (.big [2, 7, 8] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 8] [1, 3, 2, 5, 4, 7, 6, 0] 7 4)
            (.big [0, 1, 2, 3, 4, 7, 8] [1, 2, 6, 5, 3, 6, 4, 0] 6 3)
            (.big [0, 1, 2, 7, 8] [1, 0, 2, 4, 3] 4 1)
            (.big [1, 2, 7, 8] [0, 1] 3 2))
          (.big [1, 6, 8] [0, 2, 1] 2 0))
        (.branch
          (.big [1, 6, 8] [2, 1] 2 0)
          (.branch
            (.big [2, 7, 8] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 8] [2, 4, 3, 1, 6, 5, 6] 5 0)
            (.big [0, 1, 2, 3, 4, 5, 8] [3, 1, 2, 4, 6, 5, 6] 5 0)
            (.big [1, 2, 6, 7, 8] [0, 1, 4, 3] 4 2)
            (.big [1, 2, 7, 8] [0, 1] 3 2))
          (.branch
            (.big [2, 7, 8] [1, 2] 1 0)
            (.big [1, 2, 3, 4, 5, 6, 8] [1, 4, 2, 0, 3, 6, 5] 6 4)
            (.big [1, 2, 3, 4, 5, 6, 8] [2, 4, 0, 1, 3, 6, 5] 6 4)
            (.big [0, 1, 2, 7, 8] [1, 0, 2, 4, 3] 4 1)
            (.big [1, 2, 7, 8] [0, 1] 3 2))
          (.big [1, 5, 6, 8] [0, 1, 3, 2] 3 0)
          (.big [5, 6, 8] [0] 2 1))
        (.big [1, 5, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [1, 5, 8] [2, 1] 2 0)
        (.branch
          (.big [5, 6, 8] [1] 2 0)
          (.big [1, 5, 6, 8] [2, 3, 1] 3 0)
          (.branch
            (.big [2, 7, 8] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 8] [1, 3, 2, 5, 4, 5] 4 0)
            (.big [0, 1, 2, 3, 4, 7, 8] [1, 2, 3, 6, 4, 5] 6 0)
            (.big [1, 2, 5, 7, 8] [0, 1, 4, 3] 4 2)
            (.big [1, 2, 7, 8] [0, 1] 3 2))
          (.big [1, 5, 6, 8] [2, 1, 3, 2] 3 0)
          (.big [5, 6, 8] [2] 1 0))
        (.big [1, 2, 3, 4, 5, 8] [0, 1, 2, 3, 5] 4 3)
        (.big [1, 2, 3, 4, 5, 8] [0, 1, 2, 3] 5 4)
        (.big [4, 5, 8] [0] 2 1))
      (.big [1, 2, 3, 4, 8] [0, 1, 2] 4 3))
    (.big [0, 1, 2, 3, 8] [1, 0, 2, 4, 3] 4 1)
    (.big [1, 2, 3, 8] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0]` is correct. -/
theorem check_extTreeEightEPart23 :
    extTreeEightEPart23.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1]`. -/
def extTreeEightEPart24 : ExtTree :=
  .branch
    (.branch
      (.big [2, 3, 8] [1] 2 0)
      (.big [2, 3, 8] [1] 2 0)
      (.big [2, 3, 8] [1, 0, 2] 1 0)
      (.big [2, 3, 8] [2] 1 0)
      (.big [2, 3, 8] [2] 1 0))
    extTreeEightEPart22
    extTreeEightEPart23
    (.big [0, 1, 2, 8] [1, 0, 2, 3] 2 0)
    (.big [1, 2, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 1]` is correct. -/
theorem check_extTreeEightEPart24 :
    extTreeEightEPart24.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0, 1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEPart22
    check_extTreeEightEPart23
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0]`. -/
def extTreeEightEPart25 : ExtTree :=
  .branch
    (.big [0, 1, 8] [1, 2] 1 0)
    extTreeEightEPart9
    extTreeEightEPart21
    extTreeEightEPart24
    (.big [0, 1, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0]` is correct. -/
theorem check_extTreeEightEPart25 :
    extTreeEightEPart25.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEPart9
    check_extTreeEightEPart21
    check_extTreeEightEPart24
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 0]`. -/
def extTreeEightEPart26 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1, 2] 1 0)
    (.branch
      (.big [4, 5, 8] [1] 2 0)
      (.big [3, 4, 5, 8] [2, 1, 3] 1 0)
      (.branch
        (.big [4, 5, 6, 8] [1, 2] 3 0)
        (.big [3, 4, 5, 6, 8] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [1, 2, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 4, 7, 8] [1, 2, 3, 4] 5 0)
          (.big [1, 2, 3, 4, 5, 8] [3, 2, 1, 4, 0, 5] 4 0)
          (.big [1, 2, 3, 4, 7, 8] [1, 2, 3, 5] 4 0)
          (.big [1, 2, 7, 8] [1, 3] 2 0))
        (.big [3, 4, 5, 6, 8] [2, 4, 1, 3] 1 0)
        (.big [4, 5, 6, 8] [1, 3] 2 0))
      (.big [3, 4, 5, 8] [3, 1, 2] 1 0)
      (.big [4, 5, 8] [2] 1 0))
    (.branch
      (.big [4, 5, 8] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [4, 5, 6, 8] [2, 1, 3] 1 0)
        (.branch
          (.big [1, 2, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 5, 7, 8] [1, 2, 3, 4, 0] 4 2)
          (.big [1, 2, 3, 4, 5, 6, 8] [1, 4, 6, 2, 0, 3, 6] 5 3)
          (.big [1, 2, 5, 7, 8] [1, 4, 2, 0, 3] 4 0)
          (.big [1, 2, 7, 8] [1, 3] 2 0))
        (.big [4, 5, 6, 8] [3, 1, 2] 1 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [1, 2, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 6, 7, 8] [1, 2, 3, 4, 0] 4 2)
          (.big [1, 2, 3, 4, 5, 6, 7, 8] [1, 3, 6, 2, 5, 4, 0, 7] 6 0)
          (.big [1, 2, 3, 7, 8] [1, 4, 2, 3, 0] 3 1)
          (.big [1, 2, 7, 8] [1, 3] 2 0))
        (.branch
          (.big [1, 2, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 7, 8] [1, 3, 2, 0, 4] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 2, 5, 8, 4, 2, 8, 1, 2, 5, 7, 8, 6, 0, 4, 3, 1, 7, 2] 4 1)
          (.big [1, 2, 3, 7, 8] [4, 1, 2, 0, 3] 2 0)
          (.big [1, 2, 7, 8] [1, 3] 2 0))
        (.branch
          (.big [1, 2, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 6, 7, 8] [1, 3, 4, 0] 4 2)
          (.big [1, 2, 3, 4, 5, 6, 7, 8] [1, 6, 2, 4, 0, 3, 0, 7, 5, 3] 7 6)
          (.big [1, 2, 3, 7, 8] [1, 2, 4, 0, 3] 2 0)
          (.big [1, 2, 7, 8] [1, 3] 2 0))
        (.big [1, 6, 8] [2, 1] 2 0))
      (.branch
        (.big [0, 6, 8] [2, 1] 2 0)
        (.branch
          (.big [1, 2, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 5, 7, 8] [1, 3, 4, 0] 4 2)
          (.big [1, 2, 3, 4, 5, 7, 8] [1, 3, 6, 2, 5, 0, 4] 5 0)
          (.big [1, 2, 5, 7, 8] [4, 1, 2, 0, 3] 2 0)
          (.big [1, 2, 7, 8] [1, 3] 2 0))
        (.branch
          (.big [1, 2, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 5, 7, 8] [1, 3, 4, 0] 4 2)
          (.big [1, 2, 3, 4, 5, 6, 8] [6, 1, 3, 4, 2, 4, 0] 5 2)
          (.big [1, 2, 5, 7, 8] [4, 1, 2, 0, 3] 2 0)
          (.big [1, 2, 7, 8] [1, 3] 2 0))
        (.big [1, 5, 6, 8] [1, 3, 2] 3 0)
        (.big [5, 6, 8] [0] 2 1))
      (.big [1, 5, 8] [2, 1] 2 0))
    (.branch
      (.big [0, 5, 8] [2, 1] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [0, 5, 6, 8] [2, 3, 1] 3 0)
        (.branch
          (.big [1, 2, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 4, 7, 8] [1, 2, 4, 5] 3 0)
          (.big [1, 2, 3, 4, 7, 8] [1, 5, 2, 4, 0, 3] 4 0)
          (.big [1, 2, 4, 7, 8] [1, 4, 2, 0, 3] 2 0)
          (.big [1, 2, 7, 8] [1, 3] 2 0))
        (.big [1, 5, 6, 8] [1, 2, 3, 1] 3 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [1, 2, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 4, 7, 8] [1, 2, 4, 5] 3 0)
          (.big [1, 2, 3, 4, 5, 8] [5, 2, 1, 3, 0] 4 3)
          (.big [1, 2, 4, 7, 8] [4, 1, 2, 3, 0] 4 3)
          (.big [1, 2, 7, 8] [1, 3] 2 0))
        (.branch
          (.big [1, 2, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 4, 7, 8] [1, 2, 4, 5] 3 0)
          (.big [1, 2, 3, 4, 5, 8] [5, 2, 1, 3, 0] 4 3)
          (.big [1, 2, 3, 4, 7, 8] [5, 1, 3, 4, 2] 5 0)
          (.big [1, 2, 7, 8] [1, 3] 2 0))
        (.big [1, 4, 5, 6, 8] [1, 2, 4, 3] 4 0)
        (.big [4, 5, 6, 8] [0, 1] 3 2))
      (.big [1, 4, 5, 8] [1, 3, 2] 3 0)
      (.big [4, 5, 8] [0] 2 1))
    (.big [1, 4, 8] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 0]` is correct. -/
theorem check_extTreeEightEPart26 :
    extTreeEightEPart26.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, -1, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 1]`. -/
def extTreeEightEPart27 : ExtTree :=
  .branch
    (.big [0, 4, 8] [2, 1] 2 0)
    (.branch
      (.big [4, 5, 8] [1] 2 0)
      (.big [0, 4, 5, 8] [2, 3, 1] 3 0)
      (.branch
        (.big [4, 5, 6, 8] [1, 2] 3 0)
        (.big [0, 4, 5, 6, 8] [2, 3, 4, 1] 4 0)
        (.branch
          (.big [1, 2, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 7, 8] [1, 3, 4] 2 0)
          (.big [1, 2, 3, 7, 8] [1, 3, 4, 2, 0] 2 1)
          (.big [1, 2, 3, 7, 8] [1, 0, 2, 3] 4 0)
          (.big [1, 2, 7, 8] [1, 3] 2 0))
        (.branch
          (.big [1, 2, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 7, 8] [1, 3, 4] 2 0)
          (.big [0, 4, 5, 6, 8] [4, 0, 2, 3, 1] 4 3)
          (.big [1, 2, 3, 7, 8] [1, 0, 2, 3] 4 0)
          (.big [1, 2, 7, 8] [1, 3] 2 0))
        (.big [4, 5, 6, 8] [1, 3] 2 0))
      (.big [1, 4, 5, 8] [1, 2, 3, 1] 3 0)
      (.big [4, 5, 8] [2] 1 0))
    (.big [1, 2, 3, 4, 8] [1, 4, 2, 0] 3 2)
    (.big [1, 2, 3, 4, 8] [1, 2, 4] 3 0)
    (.big [3, 4, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 1]` is correct. -/
theorem check_extTreeEightEPart27 :
    extTreeEightEPart27.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, -1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, 0]`. -/
def extTreeEightEPart28 : ExtTree :=
  .branch
    (.big [1, 2, 3, 8] [1, 2] 3 0)
    (.branch
      (.big [3, 4, 8] [1] 2 0)
      (.big [1, 2, 3, 4, 8] [1, 2, 3] 4 0)
      (.big [1, 2, 3, 4, 8] [1, 2, 3, 0, 4] 3 0)
      (.big [1, 2, 3, 4, 8] [1, 2, 4] 3 0)
      (.big [3, 4, 8] [2] 1 0))
    extTreeEightEPart26
    extTreeEightEPart27
    (.big [1, 2, 3, 8] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0]` is correct. -/
theorem check_extTreeEightEPart28 :
    extTreeEightEPart28.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, -1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeEightEPart26
    check_extTreeEightEPart27
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, -1, 1]`. -/
def extTreeEightEPart29 : ExtTree :=
  .branch
    (.big [0, 3, 8] [2, 1] 2 0)
    (.branch
      (.big [3, 4, 8] [1] 2 0)
      (.big [0, 3, 4, 8] [2, 3, 1] 3 0)
      (.branch
        (.big [3, 4, 5, 8] [1, 2] 3 0)
        (.big [1, 2, 5, 8] [0, 1, 3, 0] 3 2)
        (.branch
          (.big [5, 6, 8] [1, 2] 1 0)
          (.big [1, 2, 6, 8] [0, 1, 3, 0] 3 2)
          (.branch
            (.big [0, 7, 8] [2, 1] 2 0)
            (.big [1, 2, 3, 4, 5, 7, 8] [3, 5, 2, 1, 6, 0, 6] 4 0)
            (.big [1, 2, 7, 8] [3, 1, 0] 2 1)
            (.big [1, 2, 7, 8] [1, 3] 2 0)
            (.big [2, 7, 8] [0] 2 1))
          (.big [1, 2, 6, 8] [1, 0, 3, 1] 3 2)
          (.big [3, 6, 8] [2, 1] 2 0))
        (.big [1, 2, 5, 8] [1, 0, 3, 1] 3 2)
        (.big [3, 4, 5, 8] [1, 3] 2 0))
      (.big [1, 2, 4, 8] [1, 0, 3, 1] 3 2)
      (.big [3, 4, 8] [2] 1 0))
    (.big [1, 2, 3, 8] [3, 1, 0] 2 1)
    (.big [1, 2, 3, 8] [1, 3] 2 0)
    (.big [2, 3, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, 1]` is correct. -/
theorem check_extTreeEightEPart29 :
    extTreeEightEPart29.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1]`. -/
def extTreeEightEPart30 : ExtTree :=
  .branch
    (.big [1, 2, 8] [1] 2 0)
    (.branch
      (.big [2, 3, 8] [1] 2 0)
      (.big [1, 2, 3, 8] [1, 2] 3 0)
      (.big [1, 2, 3, 8] [1, 2, 0, 3] 2 0)
      (.big [1, 2, 3, 8] [1, 3] 2 0)
      (.big [2, 3, 8] [2] 1 0))
    extTreeEightEPart28
    extTreeEightEPart29
    (.big [1, 2, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, -1]` is correct. -/
theorem check_extTreeEightEPart30 :
    extTreeEightEPart30.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeEightEPart28
    check_extTreeEightEPart29
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1]`. -/
def extTreeEightEPart31 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1] 2 0)
    (.big [1, 2, 3, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [2, 3, 4, 8] [1, 2] 3 0)
      (.big [1, 2, 3, 4, 8] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [4, 5, 8] [1, 2] 1 0)
        (.branch
          (.big [5, 6, 8] [1] 2 0)
          (.big [4, 5, 6, 8] [2, 1, 3] 1 0)
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [1, 2, 7, 8] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 4, 5, 8] [4, 3, 1, 5, 0, 2] 5 1)
            (.big [1, 2, 7, 8] [3, 1, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.big [4, 5, 6, 8] [3, 1, 2] 1 0)
          (.big [5, 6, 8] [2] 1 0))
        (.branch
          (.big [5, 6, 8] [1, 2] 1 0)
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [1, 2, 7, 8] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 4, 5, 6, 8] [5, 1, 3, 4, 2, 6, 0] 6 1)
            (.big [1, 2, 7, 8] [3, 1, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [1, 2, 7, 8] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 4, 5, 7, 8] [2, 1, 6, 3, 4, 5, 0, 1] 4 0)
            (.big [1, 2, 7, 8] [3, 1, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [1, 2, 7, 8] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 4, 5, 6, 7, 8] [7, 1, 3, 6, 2, 5, 1, 4] 2 0)
            (.big [1, 2, 7, 8] [3, 1, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.big [2, 6, 8] [2, 1] 2 0))
        (.branch
          (.big [0, 6, 8] [2, 1] 2 0)
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [1, 2, 7, 8] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 4, 5, 8] [1, 3, 5, 4, 0, 2, 1] 5 4)
            (.big [1, 2, 7, 8] [3, 1, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.branch
            (.big [2, 7, 8] [1] 2 0)
            (.big [1, 2, 7, 8] [2, 1, 3] 1 0)
            (.big [2, 3, 4, 5, 6, 8] [5, 3, 1, 0, 2, 3] 4 2)
            (.big [1, 2, 7, 8] [3, 1, 2] 1 0)
            (.big [2, 7, 8] [2] 1 0))
          (.big [2, 5, 6, 8] [1, 3, 2] 3 0)
          (.big [5, 6, 8] [0] 2 1))
        (.big [2, 5, 8] [2, 1] 2 0))
      (.big [1, 2, 3, 4, 8] [2, 4, 1, 3] 1 0)
      (.big [2, 3, 4, 8] [1, 3] 2 0))
    (.big [1, 2, 3, 8] [3, 1, 2] 1 0)
    (.big [2, 3, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1]` is correct. -/
theorem check_extTreeEightEPart31 :
    extTreeEightEPart31.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, -1]`. -/
def extTreeEightEPart32 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1] 2 0)
    (.big [2, 3, 4, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [3, 4, 5, 8] [1, 2] 3 0)
      (.big [2, 3, 4, 5, 8] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [2, 3, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 7, 8] [2, 3, 1, 4] 1 0)
          (.big [0, 3, 4, 5, 6, 8] [3, 4, 5, 1, 2, 0] 5 1)
          (.big [1, 2, 3, 7, 8] [2, 4, 1, 3] 1 0)
          (.big [2, 3, 7, 8] [1, 3] 2 0))
        (.branch
          (.big [2, 3, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 7, 8] [2, 3, 1, 4] 1 0)
          (.big [1, 2, 3, 4, 5, 7, 8] [1, 3, 2, 5, 6, 1, 4, 0, 3, 2] 6 0)
          (.big [1, 2, 3, 7, 8] [2, 4, 1, 3] 1 0)
          (.big [2, 3, 7, 8] [1, 3] 2 0))
        (.branch
          (.big [2, 3, 7, 8] [1, 2] 3 0)
          (.big [1, 2, 3, 7, 8] [2, 3, 1, 4] 1 0)
          (.big [2, 3, 4, 5, 6, 8] [2, 3, 5, 1, 4] 1 0)
          (.big [1, 2, 3, 7, 8] [2, 4, 1, 3] 1 0)
          (.big [2, 3, 7, 8] [1, 3] 2 0))
        (.big [3, 6, 8] [2, 1] 2 0))
      (.big [2, 3, 4, 5, 8] [2, 4, 1, 3] 1 0)
      (.big [3, 4, 5, 8] [1, 3] 2 0))
    (.big [2, 3, 4, 8] [3, 1, 2] 1 0)
    (.big [3, 4, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, -1]` is correct. -/
theorem check_extTreeEightEPart32 :
    extTreeEightEPart32.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, 0]`. -/
def extTreeEightEPart33 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1, 2] 1 0)
    (.branch
      (.big [4, 5, 8] [1] 2 0)
      (.big [3, 4, 5, 8] [2, 1, 3] 1 0)
      (.branch
        (.big [4, 5, 6, 8] [1, 2] 3 0)
        (.big [3, 4, 5, 6, 8] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 7, 8] [3, 4, 2, 1, 5] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [4, 2, 0, 5, 7, 3, 0, 1, 6, 2, 8, 1, 5] 6 1)
          (.big [0, 1, 2, 4, 7, 8] [0, 1, 2, 5, 4] 5 3)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.big [3, 4, 5, 6, 8] [2, 4, 1, 3] 1 0)
        (.big [4, 5, 6, 8] [1, 3] 2 0))
      (.big [3, 4, 5, 8] [3, 1, 2] 1 0)
      (.big [4, 5, 8] [2] 1 0))
    (.branch
      (.big [4, 5, 8] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [4, 5, 6, 8] [2, 1, 3] 1 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 7, 8] [2, 5, 4, 1, 6, 3, 1] 3 0)
          (.next .affineE₈ [0, 8, 5, 1, 6, 4, 2, 5, 7] [4, 1, 5, 3, 2, 7, 6, 8, 0])
          (.big [0, 1, 2, 5, 7, 8] [0, 1, 2, 5, 4] 5 3)
          (.big [5, 7, 8] [2, 1] 2 0))
        (.big [4, 5, 6, 8] [3, 1, 2] 1 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 8] [2, 6, 1, 5, 7, 3, 4, 0, 1] 7 3)
          (.next .affineE₈ [0, 8, 6, 5, 4, 3, 1] [3, 1, 2, 7, 4, 5, 6, 8, 0])
          (.big [0, 1, 2, 6, 7, 8] [0, 1, 2, 5, 4] 5 3)
          (.big [6, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.next .affineE₈ [0, 8, 7, 1] [7, 1, 8, 0, 2, 3, 4, 5, 6])
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [7, 4, 2, 7, 1, 3, 0, 2, 7, 4, 6, 5, 8, 2, 0, 6, 8, 6] 8 7)
          (.big [0, 1, 2, 3, 7, 8] [1, 3, 2, 0, 5, 4, 5] 4 3)
          (.big [0, 1, 2, 7, 8] [0, 1, 2] 4 3))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 8] [7, 6, 4, 2, 1, 3, 5, 0] 5 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 0, 5, 4, 3, 1, 6, 8, 6] 8 7)
          (.big [0, 1, 2, 6, 7, 8] [2, 0, 1, 4, 5, 4] 5 3)
          (.big [0, 1, 2, 7, 8] [0, 1, 2] 4 3))
        (.big [0, 6, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [0, 6, 8] [2, 1] 2 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 7, 8] [5, 6, 2, 3, 1, 5, 4] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 7, 8] [2, 0, 4, 3, 1, 5, 7, 6] 5 1)
          (.big [0, 1, 2, 6, 7, 8] [0, 1, 2, 5, 4] 5 3)
          (.big [6, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 8] [4, 6, 2, 7, 3, 1, 5] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 8] [2, 5, 0, 3, 1, 4, 7, 6] 7 5)
          (.big [0, 1, 2, 3, 5, 7, 8] [2, 3, 0, 1, 4, 6, 5] 6 4)
          (.big [0, 1, 2, 7, 8] [0, 1, 2] 4 3))
        (.big [0, 5, 6, 8] [0, 1, 3, 2] 3 0)
        (.big [5, 6, 8] [0] 2 1))
      (.big [0, 5, 8] [0, 2, 1] 2 0))
    (.branch
      (.big [0, 5, 8] [2, 1] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [0, 5, 6, 8] [2, 3, 1] 3 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 7, 8] [4, 5, 2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 7, 8] [2, 0, 3, 1, 4, 6, 4] 6 5)
          (.big [0, 1, 2, 5, 7, 8] [0, 1, 2, 5, 4] 5 3)
          (.big [5, 7, 8] [2, 1] 2 0))
        (.big [0, 5, 6, 8] [2, 1, 3, 2] 3 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [2, 3, 4, 5, 7, 8] [4, 5, 1, 2, 0] 3 2)
          (.big [0, 1, 2, 3, 4, 5, 8] [4, 2, 0, 1, 6, 3, 5] 6 4)
          (.big [0, 1, 2, 6, 7, 8] [0, 1, 2, 5, 4] 5 3)
          (.big [6, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 7, 8] [1, 6, 5, 2, 3, 0] 4 3)
          (.big [0, 1, 2, 3, 4, 5, 8] [2, 0, 3, 1, 4, 6] 5 4)
          (.big [0, 1, 2, 3, 4, 7, 8] [2, 3, 1, 4, 0, 6] 5 4)
          (.big [0, 1, 2, 7, 8] [0, 1, 2] 4 3))
        (.big [0, 4, 5, 6, 8] [0, 1, 2, 4, 3] 4 0)
        (.big [4, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 4, 5, 8] [0, 1, 3, 2] 3 0)
      (.big [4, 5, 8] [0] 2 1))
    (.big [0, 4, 8] [0, 2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, 0]` is correct. -/
theorem check_extTreeEightEPart33 :
    extTreeEightEPart33.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, 1]`. -/
def extTreeEightEPart34 : ExtTree :=
  .branch
    (.big [0, 4, 8] [2, 1] 2 0)
    (.branch
      (.big [4, 5, 8] [1] 2 0)
      (.big [0, 4, 5, 8] [2, 3, 1] 3 0)
      (.branch
        (.big [4, 5, 6, 8] [1, 2] 3 0)
        (.big [0, 4, 5, 6, 8] [2, 3, 4, 1] 4 0)
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 7, 8] [3, 4, 1, 2] 1 0)
          (.big [0, 1, 2, 3, 7, 8] [1, 0, 2, 4, 3, 5] 3 2)
          (.big [0, 1, 2, 3, 7, 8] [0, 1, 2, 3, 4] 5 2)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 7, 8] [3, 4, 1, 2] 1 0)
          (.big [0, 2, 4, 5, 6, 8] [1, 5, 3, 4, 2, 0] 5 4)
          (.big [0, 1, 2, 3, 7, 8] [0, 1, 2, 3, 4] 5 2)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.big [4, 5, 6, 8] [1, 3] 2 0))
      (.big [0, 4, 5, 8] [2, 1, 3, 2] 3 0)
      (.big [4, 5, 8] [2] 1 0))
    (.big [0, 1, 2, 3, 4, 8] [0, 1, 2, 3, 5] 4 3)
    (.big [0, 1, 2, 3, 4, 8] [0, 1, 2, 3] 5 4)
    (.big [3, 4, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, 1]` is correct. -/
theorem check_extTreeEightEPart34 :
    extTreeEightEPart34.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 0]`. -/
def extTreeEightEPart35 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1, 2] 1 0)
    extTreeEightEPart32
    extTreeEightEPart33
    extTreeEightEPart34
    (.big [0, 1, 2, 3, 8] [0, 1, 2] 4 3)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0]` is correct. -/
theorem check_extTreeEightEPart35 :
    extTreeEightEPart35.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEPart32
    check_extTreeEightEPart33
    check_extTreeEightEPart34
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 0, 1]`. -/
def extTreeEightEPart36 : ExtTree :=
  .branch
    (.big [0, 3, 8] [2, 1] 2 0)
    (.branch
      (.big [3, 4, 8] [1] 2 0)
      (.big [0, 3, 4, 8] [2, 3, 1] 3 0)
      (.branch
        (.big [3, 4, 5, 8] [1, 2] 3 0)
        (.big [0, 1, 2, 5, 8] [0, 1, 4, 2] 4 3)
        (.branch
          (.big [5, 6, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 6, 8] [0, 1, 4, 2] 4 3)
          (.branch
            (.big [0, 7, 8] [2, 1] 2 0)
            (.next .affineE₈ [3, 7, 2, 4, 5, 1, 6, 7, 8, 5, 1, 2, 3] [5, 8, 1, 4, 2, 3, 7, 6, 0])
            (.big [0, 1, 2, 7, 8] [0, 1, 2, 4] 3 2)
            (.big [0, 1, 2, 7, 8] [0, 1, 2] 4 3)
            (.big [2, 7, 8] [0] 2 1))
          (.big [0, 1, 2, 6, 8] [0, 1, 2, 4, 2] 4 3)
          (.big [3, 6, 8] [2, 1] 2 0))
        (.big [0, 1, 2, 5, 8] [0, 1, 2, 4, 2] 4 3)
        (.big [3, 4, 5, 8] [1, 3] 2 0))
      (.big [0, 3, 4, 8] [2, 1, 3, 2] 3 0)
      (.big [3, 4, 8] [2] 1 0))
    (.big [0, 1, 2, 3, 8] [0, 1, 2, 4] 3 2)
    (.big [0, 1, 2, 3, 8] [0, 1, 2] 4 3)
    (.big [2, 3, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0, 1]` is correct. -/
theorem check_extTreeEightEPart36 :
    extTreeEightEPart36.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0]`. -/
def extTreeEightEPart37 : ExtTree :=
  .branch
    (.big [1, 2, 8] [1, 2] 1 0)
    extTreeEightEPart31
    extTreeEightEPart35
    extTreeEightEPart36
    (.big [0, 1, 2, 8] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[1, 0]` is correct. -/
theorem check_extTreeEightEPart37 :
    extTreeEightEPart37.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEPart31
    check_extTreeEightEPart35
    check_extTreeEightEPart36
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 1]`. -/
def extTreeEightEPart38 : ExtTree :=
  .branch
    (.big [0, 1, 2, 8] [0, 3] 2 1)
    (.branch
      (.big [2, 3, 8] [1] 2 0)
      (.big [0, 1, 2, 3, 8] [0, 3, 4] 2 1)
      (.branch
        (.big [0, 1, 4, 8] [0, 3] 2 1)
        (.big [0, 1, 4, 8] [0, 3, 1] 3 2)
        (.branch
          (.big [0, 1, 5, 8] [0, 3] 2 1)
          (.big [0, 1, 5, 8] [0, 3, 1] 3 2)
          (.branch
            (.big [0, 1, 6, 8] [0, 3] 2 1)
            (.big [0, 1, 6, 8] [0, 3, 1] 3 2)
            (.branch
              (.big [2, 7, 8] [1] 2 0)
              (.big [0, 1, 2, 7, 8] [0, 3, 4] 2 1)
              (.big [0, 1, 2, 3, 4, 5, 7, 8] [3, 2, 0, 4, 1, 7, 5, 6, 3] 7 6)
              (.big [0, 1, 7, 8] [0, 1, 3, 1] 3 2)
              (.big [2, 7, 8] [2] 1 0))
            (.big [0, 1, 6, 8] [0, 1, 3, 1] 3 2)
            (.big [2, 6, 8] [2, 1] 2 0))
          (.big [0, 1, 5, 8] [0, 1, 3, 1] 3 2)
          (.big [2, 5, 8] [2, 1] 2 0))
        (.big [0, 1, 4, 8] [0, 1, 3, 1] 3 2)
        (.big [2, 3, 4, 8] [1, 3] 2 0))
      (.big [0, 1, 3, 8] [0, 1, 3, 1] 3 2)
      (.big [2, 3, 8] [2] 1 0))
    (.big [0, 1, 2, 8] [0, 1, 3] 2 1)
    (.big [0, 1, 2, 8] [0, 1] 3 2)
    (.big [1, 2, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 1]` is correct. -/
theorem check_extTreeEightEPart38 :
    extTreeEightEPart38.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1]`. -/
def extTreeEightEPart39 : ExtTree :=
  .branch
    (.branch
      (.big [1, 2, 8] [1] 2 0)
      (.big [1, 2, 8] [1] 2 0)
      (.big [1, 2, 8] [1, 0, 2] 1 0)
      (.big [1, 2, 8] [2] 1 0)
      (.big [1, 2, 8] [2] 1 0))
    extTreeEightEPart30
    extTreeEightEPart37
    extTreeEightEPart38
    (.big [0, 1, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1]` is correct. -/
theorem check_extTreeEightEPart39 :
    extTreeEightEPart39.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEPart30
    check_extTreeEightEPart37
    check_extTreeEightEPart38
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[2]`. -/
def extTreeEightEPart40 : ExtTree :=
  .branch
    (.big [0, 1, 8] [2] 1 0)
    (.branch
      (.big [1, 2, 8] [1] 2 0)
      (.big [0, 1, 2, 8] [2, 3] 1 0)
      (.branch
        (.big [0, 3, 8] [2] 1 0)
        (.big [0, 3, 8] [2, 0] 2 1)
        (.branch
          (.big [0, 4, 8] [2] 1 0)
          (.big [0, 4, 8] [2, 0] 2 1)
          (.branch
            (.big [0, 5, 8] [2] 1 0)
            (.big [0, 5, 8] [2, 0] 2 1)
            (.branch
              (.big [0, 6, 8] [2] 1 0)
              (.big [0, 6, 8] [2, 0] 2 1)
              (.branch
                (.big [0, 7, 8] [2] 1 0)
                (.big [0, 7, 8] [2, 0] 2 1)
                (.big [0, 1, 2, 3, 4, 5, 7, 8] [2, 3, 1, 5, 4, 0, 7, 6, 3] 6 1)
                (.big [0, 7, 8] [0, 2, 0] 2 1)
                (.big [0, 7, 8] [0, 2] 1 0))
              (.big [0, 6, 8] [0, 2, 0] 2 1)
              (.big [0, 6, 8] [0, 2] 1 0))
            (.big [0, 5, 8] [0, 2, 0] 2 1)
            (.big [0, 5, 8] [0, 2] 1 0))
          (.big [0, 4, 8] [0, 2, 0] 2 1)
          (.big [0, 4, 8] [0, 2] 1 0))
        (.big [0, 3, 8] [0, 2, 0] 2 1)
        (.big [0, 3, 8] [0, 2] 1 0))
      (.big [0, 2, 8] [0, 2, 0] 2 1)
      (.big [1, 2, 8] [2] 1 0))
    (.big [0, 1, 8] [0, 2] 1 0)
    (.big [0, 1, 8] [0] 2 1)
    (.big [0, 1, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[2]` is correct. -/
theorem check_extTreeEightEPart40 :
    extTreeEightEPart40.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [2] = true :=
  by decide +kernel

/-- The certificate for the one-vertex extensions of the representative of type `E₈`. -/
def extTreeEightE : ExtTree :=
  .branch
    (.branch
      (.big [0, 1, 8] [1] 2 0)
      (.big [0, 1, 8] [1] 2 0)
      (.big [0, 1, 8] [1, 0, 2] 1 0)
      (.big [0, 1, 8] [2] 1 0)
      (.big [0, 1, 8] [2] 1 0))
    extTreeEightEPart8
    extTreeEightEPart25
    extTreeEightEPart39
    extTreeEightEPart40

/-- The certificate for the one-vertex extensions of type `E₈` is correct. -/
theorem check_extTreeEightE :
    extTreeEightE.check (repRows .E₈)
      (ExceptionalType.rank .E₈) [.affineE₈] [] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEPart8
    check_extTreeEightEPart25
    check_extTreeEightEPart39
    check_extTreeEightEPart40

end Cluster.Quiv
